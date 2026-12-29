import OMAStatements.S_arxiv_2410_10147
noncomputable section
namespace HalfOrder
namespace Packed
open Finset
def radix (k:ℕ):ℕ:=2^(k+1)
def guardWord (k n:ℕ):=(radix k ^ n - 1) / (radix k - 1)*2^k
lemma radix_twice (k:ℕ):radix k=2^k+2^k:=by
 unfold radix; rw [pow_succ]; omega
lemma guard_succ (k n:ℕ):
   guardWord k (n+1)=2^k+radix k*guardWord k n:=by
 have hr:1 < radix k:=by unfold radix; exact one_lt_pow₀ (by decide) (by omega)
 have h:∀ j,(radix k ^ j-1)/(radix k - 1)= ∑ i ∈ range j,radix k^i:=by
   intro j
   rw [← Nat.geomSum_eq hr]
 unfold guardWord
 rw [h,h,sum_range_succ',pow_zero]
 simp_rw [pow_succ']
 rw [← mul_sum]
 grobner -abstractProof
def word (k n:ℕ) (a:ℕ→ ℕ):=∑ i ∈ range n,a i*radix k ^ i
lemma word_succ (k n:ℕ) (a:ℕ→ ℕ):
   word k (n+1) a= a 0+radix k*word k n (fun i=>a (i+1)):=by
 unfold word
 rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
 congr 1
 apply sum_congr rfl
 intro i _
 grobner -abstractProof
lemma lowBit (k a b:ℕ) (ha:a < radix k):
   (a+radix k*b).testBit k= a.testBit k:=by
 have h:=Nat.testBit_mod_two_pow (a+radix k*b) (k+1) k
 change ((a+radix k*b)%radix k).testBit k= _ at h
 rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha] at h
 simpa using h.symm
lemma shiftBit (k a b i:ℕ) (ha:a < radix k):
   (a+radix k*b).testBit (i+(k+1))= b.testBit i:=by
 rw [← Nat.testBit_div_two_pow]
 change ((a+radix k*b)/radix k).testBit i= _
 rw [Nat.add_mul_div_left _ _ (by omega:0 < radix k),Nat.div_eq_of_lt ha,zero_add]
lemma checkDigits {k n:ℕ} (a:ℕ→ ℕ)
   (ha:∀ i < n,a i < radix k)
   (hb:∀ i,(guardWord k n).testBit i= true→ (word k n a).testBit i= true):
   ∀ i < n,2^k≤ a i:=by
 induction n generalizing a with
 | zero=>simp
 | succ n ih=>
   have ha0:=ha 0 (by omega)
   have hk:2^k < radix k:=by rw [radix_twice]; exact Nat.lt_add_of_pos_right (by positivity)
   rw [guard_succ,word_succ] at hb
   intro i hi
   cases i with
   | zero=>
     have h:=hb k
     rw [lowBit _ _ _ hk,lowBit _ _ _ ha0] at h
     have hs:(2^k:ℕ).testBit k= true:=by simp
     by_contra! hlt
     exact Bool.noConfusion ((h hs).symm.trans (Nat.testBit_eq_false_of_lt hlt))
   | succ j=>
     refine ih (fun i=>a (i+1)) (fun i h=>ha _ (by omega)) ?_ j (by omega)
     intro i
     have h:=hb (i+(k+1))
     rw [shiftBit _ _ _ _ hk,shiftBit _ _ _ _ ha0] at h
     exact h
lemma cmpDigits {k n:ℕ} {a b:ℕ→ ℕ}
   (ha:∀ i < n,a i < 2^k) (hb:∀ i < n,b i < 2^k)
   (h:(guardWord k n+word k n a - word k n b) &&& guardWord k n= guardWord k n):
   ∀ i < n,b i≤ a i:=by
 let f:=fun i=>2^k+a i - b i
 have he:word k n f+word k n b= guardWord k n+word k n a:=by
   clear h
   unfold f
   induction n generalizing a b with
   | zero=>simp [word,guardWord]
   | succ n ih=>
     have hi:=@ih (fun i=>a (i+1)) (fun i=>b (i+1))
       (fun i h=>ha _ (by omega)) (fun i h=>hb _ (by omega))
     rw [word_succ,word_succ k n b,guard_succ,word_succ k n a]
     have h0:=hb 0 (by omega)
     have he0:(2^k+a 0 - b 0)+b 0=2^k+a 0:=by omega
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) he0+radix k*hi
 rw [← he,Nat.add_sub_cancel] at h
 have hd:=checkDigits (k:=k) (n:=n) f (by
   intro i hi
   unfold f
   rw [radix_twice]
   have:=ha i hi
   omega) (by
   intro i hi
   have ht:=congrArg (fun z:ℕ=>z.testBit i) h
   simpa [Nat.testBit_and,hi] using ht)
 intro i hi
 have hf:=hd i hi
 unfold f at hf
 have hp:0 < (2:ℕ)^k:=by positivity
 omega
lemma histogram {I:Type} [Fintype I] {n:ℕ} {f:I→ ℕ}
   (hf:∀ i,f i < n) {R:Type} [CommSemiring R] (g:ℕ→ R):
   (∑ i,g (f i))= ∑ j ∈ range n,((univ.filter (fun i=>f i= j)).card:R)*g j:=by
 have h:∀ j,((univ.filter (fun i=>f i= j)).card:R)*g j =
     ∑ i,if f i= j then g j else 0:=by
   intro j
   rw [← sum_filter,sum_const,nsmul_eq_mul]
 simp_rw [h]
 rw [sum_comm]
 exact sum_congr rfl (fun i _=>by simp [hf i])
namespace Four
open Finset
structure Box where
 i:ℕ
 j:ℕ
 l:ℕ
 r:ℕ
def Box.add (a b:Box):Box:=⟨a.i+b.i,a.j+b.j,a.l+b.l,a.r+b.r⟩
def Box.join (a b:Box):Box:=⟨max a.i b.i,max a.j b.j,max a.l b.l,max a.r b.r⟩
def Box.le (a b:Box):Prop:=a.i≤ b.i∧a.j≤ b.j∧a.l≤ b.l∧a.r≤ b.r
def Box.code (A B C:ℕ) (t:Box):ℕ:=t.i+A*(t.j+B*(t.l+C*t.r))
def Box.mon (x y z o:ℝ) (t:Box):ℝ:=x^t.i*y^t.j*z^t.l*o^t.r
structure Pack where
 deg:Box
 count:ℕ
 val:ℕ
def Pack.add (a b:Pack):Pack:=
 ⟨a.deg.join b.deg,a.count+b.count,a.val+b.val⟩
def Pack.mul (a b:Pack):Pack:=
 ⟨a.deg.add b.deg,a.count*b.count,a.val*b.val⟩
def Pack.const (c:ℕ):Pack:=⟨⟨0,0,0,0⟩,c,c⟩
def Pack.atom (k A B C:ℕ) (d:Box):Pack:=⟨d,1,radix k ^ d.code A B C⟩
def Good (k A B C:ℕ) (x y z o w:ℝ) (p:Pack):Prop:=
 ∃ (I:Type) (_:Fintype I) (f:I→ Box),
   (∀ i,(f i).le p.deg)∧
   Fintype.card I= p.count∧
   (∑ i,radix k ^ (f i).code A B C)= p.val∧
   (∑ i,(f i).mon x y z o)= w
variable {k A B C:ℕ} {x y z o w u:ℝ} {p q:Pack}
theorem Good.const (c:ℕ):Good k A B C x y z o (c:ℝ) (.const c):=by
 refine ⟨Fin c,inferInstance,fun _=>⟨0,0,0,0⟩,?_⟩
 simp [Pack.const,Box.le,Box.code,Box.mon]
theorem Good.atom (d:Box):Good k A B C x y z o (d.mon x y z o) (.atom k A B C d):=by
 refine ⟨Unit,inferInstance,fun _=>d,?_⟩
 simp [Pack.atom,Box.le]
theorem Good.add (a:Good k A B C x y z o w p) (b:Good k A B C x y z o u q):
   Good k A B C x y z o (w+u) (p.add q):=by
 obtain ⟨I,dI,f,hf,rfl',hp,hw⟩:=a
 obtain ⟨J,dJ,g,hg,rfl'',hq,hu⟩:=b
 refine ⟨I ⊕ J,inferInstance,Sum.elim f g,?_,?_,?_,?_⟩
 · rintro (i|j)
   · have h:=hf i
     exact ⟨le_max_of_le_left h.1,le_max_of_le_left h.2.1,le_max_of_le_left h.2.2.1,le_max_of_le_left h.2.2.2⟩
   · have h:=hg j
     exact ⟨le_max_of_le_right h.1,le_max_of_le_right h.2.1,le_max_of_le_right h.2.2.1,le_max_of_le_right h.2.2.2⟩
 · simp [Fintype.card_sum,rfl',rfl'',Pack.add]
 · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hp,hq,Pack.add]
 · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hw,hu]
theorem Good.mul (a:Good k A B C x y z o w p) (b:Good k A B C x y z o u q):
   Good k A B C x y z o (w*u) (p.mul q):=by
 obtain ⟨I,dI,f,hf,hi,hp,hw⟩:=a
 obtain ⟨J,dJ,g,hg,hj,hq,hu⟩:=b
 refine ⟨I × J,inferInstance,fun t=>(f t.1).add (g t.2),?_,?_,?_,?_⟩
 · rintro ⟨i,j⟩
   exact ⟨Nat.add_le_add (hf i).1 (hg j).1,Nat.add_le_add (hf i).2.1 (hg j).2.1,
     Nat.add_le_add (hf i).2.2.1 (hg j).2.2.1,Nat.add_le_add (hf i).2.2.2 (hg j).2.2.2⟩
 · simp [Fintype.card_prod,hi,hj,Pack.mul]
 · change _= p.val*q.val
   rw [← hp,← hq,Fintype.sum_prod_type,sum_mul]
   apply sum_congr rfl
   intro i _
   rw [mul_sum]
   apply sum_congr rfl
   intro j _
   rw [← pow_add]
   congr 1
   simp only [Box.add,Box.code]
   grobner -abstractProof
 · rw [← hw,← hu,Fintype.sum_prod_type,sum_mul]
   apply sum_congr rfl
   intro i _
   rw [mul_sum]
   apply sum_congr rfl
   intro j _
   simp only [Box.mon,Box.add,pow_add]
   grobner -abstractProof
def Box.read (A B C v:ℕ):Box:=⟨v%A,(v/A)%B,((v/A)/B)%C,((v/A)/B)/C⟩
lemma Box.read_code {t:Box} (hi:t.i < A) (hj:t.j < B) (hl:t.l < C):
   Box.read A B C (t.code A B C)= t:=by
 unfold Box.read Box.code
 rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
   Nat.add_mul_div_left _ _ (by omega:0 < A),Nat.div_eq_of_lt hi,zero_add,
   Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj,
   Nat.add_mul_div_left _ _ (by omega:0 < B),Nat.div_eq_of_lt hj,zero_add,
   Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
   Nat.add_mul_div_left _ _ (by omega:0 < C),Nat.div_eq_of_lt hl,zero_add]
lemma Good.readout {n:ℕ} (a:Good k A B C x y z o w p)
   (h₁:p.deg.i < A) (h₂:p.deg.j < B) (hl:p.deg.l < C) (h₃:p.deg.code A B C < n)
   (hc:p.count < 2^k):
   ∃ c:ℕ→ ℕ,(∀ i < n,c i < 2^k)∧
     word k n c= p.val∧
     (∑ j ∈ range n,(c j:ℝ)*(Box.read A B C j).mon x y z o)= w:=by
 obtain ⟨I,dI,f,hf,hi,hp,hw⟩:=a
 let F:=fun i=>(f i).code A B C
 have hF:∀ i,F i < n:=by
   intro i
   exact lt_of_le_of_lt (Nat.add_le_add (hf i).1
     (Nat.mul_le_mul_left A (Nat.add_le_add (hf i).2.1 (Nat.mul_le_mul_left B (Nat.add_le_add (hf i).2.2.1 (Nat.mul_le_mul_left C (hf i).2.2.2)))))) h₃
 refine ⟨fun j=>(univ.filter (fun i=>F i= j)).card,?_,?_,?_⟩
 · intro j _
   apply lt_of_le_of_lt (card_filter_le _ _)
   rw [card_univ,hi]; exact hc
 · simpa only [Nat.cast_id,word,F] using (histogram hF (fun j=>radix k ^ j)).symm.trans hp
 · rw [← histogram hF (fun j=>(Box.read A B C j).mon x y z o),← hw]
   exact sum_congr rfl (fun i _=>by
     change (Box.read A B C ((f i).code A B C)).mon x y z o= _
     rw [Box.read_code ((hf i).1.trans_lt h₁) ((hf i).2.1.trans_lt h₂) ((hf i).2.2.1.trans_lt hl)])
def fits (k A B C n:ℕ) (p:Pack):Bool:=
 decide (p.deg.i < A∧p.deg.j < B∧p.deg.l < C∧p.deg.code A B C < n∧p.count < 2^k)
def check (k A B C n:ℕ) (p q:Pack):Bool:=
 fits k A B C n p && fits k A B C n q &&
   (((guardWord k n+p.val - q.val) &&& guardWord k n) == guardWord k n)
theorem verified {n:ℕ} (hx:0≤ x) (hy:0≤ y) (hz:0≤ z) (ho:0≤ o)
   (a:Good k A B C x y z o w p) (b:Good k A B C x y z o u q)
   (h:check k A B C n p q= true):u≤ w:=by
 simp only [check,fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
 obtain ⟨⟨⟨h1,h2,hL,h3,h4⟩,⟨h5,h6,hM,h7,h8⟩⟩,ht⟩:=h
 obtain ⟨c,hc,ec,ew⟩:=a.readout h1 h2 hL h3 h4
 obtain ⟨d,hd,ed,eu⟩:=b.readout h5 h6 hM h7 h8
 rw [← ec,← ed] at ht
 rw [← ew,← eu]
 apply sum_le_sum
 intro i hi
 have:d i≤ c i:=cmpDigits hc hd ht i (mem_range.mp hi)
 exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by unfold Box.mon; positivity)
structure Diff where
 p:Pack
 q:Pack
def Diff.add (a b:Diff):Diff:=⟨a.p.add b.p,a.q.add b.q⟩
def Diff.sub (a b:Diff):Diff:=⟨a.p.add b.q,a.q.add b.p⟩
def Diff.mul (a b:Diff):Diff:=
 ⟨(a.p.mul b.p).add (a.q.mul b.q),(a.p.mul b.q).add (a.q.mul b.p)⟩
def Diff.unit (p:Pack):Diff:=⟨p,.const 0⟩
def Diff.pow (a:Diff):ℕ→ Diff
 | 0=>.unit (.const 1)
 | n+1=>(a.pow n).mul a
def Valid (k A B C:ℕ) (x y z o w:ℝ) (a:Diff):Prop:=
 ∃ s t:ℝ,Good k A B C x y z o s a.p∧Good k A B C x y z o t a.q∧w= s-t
variable {a b:Diff}
lemma Valid.unit (h:Good k A B C x y z o w p):
   Valid k A B C x y z o w (.unit p):=
 ⟨_,_,h,Good.const 0,by simp⟩
lemma Valid.add (h:Valid k A B C x y z o w a) (g:Valid k A B C x y z o u b):
   Valid k A B C x y z o (w+u) (a.add b):=by
 obtain ⟨_,_,ha,hb,rfl⟩:=h
 obtain ⟨_,_,hc,hd,rfl⟩:=g
 exact ⟨_,_,ha.add hc,hb.add hd,by (clear * -;grobner -abstractProof)⟩
lemma Valid.sub (h:Valid k A B C x y z o w a) (g:Valid k A B C x y z o u b):
   Valid k A B C x y z o (w-u) (a.sub b):=by
 obtain ⟨_,_,ha,hb,rfl⟩:=h
 obtain ⟨_,_,hc,hd,rfl⟩:=g
 exact ⟨_,_,ha.add hd,hb.add hc,by (clear * -;grobner -abstractProof)⟩
lemma Valid.mul (h:Valid k A B C x y z o w a) (g:Valid k A B C x y z o u b):
   Valid k A B C x y z o (w*u) (a.mul b):=by
 obtain ⟨_,_,ha,hb,rfl⟩:=h
 obtain ⟨_,_,hc,hd,rfl⟩:=g
 exact ⟨_,_,(ha.mul hc).add (hb.mul hd),(ha.mul hd).add (hb.mul hc),by (clear * -;grobner -abstractProof)⟩
lemma Valid.pow (h:Valid k A B C x y z o w a) (n:ℕ):
   Valid k A B C x y z o (w^n) (a.pow n):=by
 induction n with
 | zero=>
   simpa only [pow_zero,Nat.cast_one,Diff.pow] using
     (Valid.unit (Good.const (k:=k) (A:=A) (B:=B) (C:=C) (x:=x) (y:=y) (z:=z) (o:=o) 1))
 | succ n ih=>rw [pow_succ,Diff.pow]; exact ih.mul h
end Four
end Packed
def mix (p r t:ℝ):=Real.sqrt ((1-p)*r^2+p*t^2)
lemma mix_lo {p r t:ℝ} (hp:0≤ p) (hp':p≤1):
   (1-p)*r+p*t≤ mix p r t:=by
 apply Real.le_sqrt_of_sq_le
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp') hp) (sq_nonneg (r-t))]
lemma new_prod {A B a b d D:ℝ}
   (ha:a^2=(1-d^2)*A^2+d^2*B^2) (hb:b^2=(1-d^2)*B^2+d^2*A^2)
   (hD:D=a+b-A-B):
   D*(A+B+D/2)*(2*A*B+D*(A+B+D/2))= d^2*(1-d^2)*(B-A)^2*(A+B)^2:=by
 have e:D*(A+B+D/2)= a*b-A*B:=by rw [hD]; linarith («discharger»:=by clear * -;grobner -abstractProof) only [ha,hb]
 rw [e]
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) b^2*ha+((1-d^2)*A^2+d^2*B^2)*hb
end HalfOrder
namespace HalfOrder
namespace Packed.Four
open Finset
variable {k A B C:ℕ} {x y z o:ℝ}
inductive Term where
 | X | Y | Z | U
 | num (c:ℕ)
 | add (f g:Term)
 | sub (f g:Term)
 | mul (f g:Term)
 | pow (f:Term) (n:ℕ)
instance:Add Term:=⟨Term.add⟩
instance:Sub Term:=⟨Term.sub⟩
instance:Mul Term:=⟨Term.mul⟩
instance (n:ℕ):OfNat Term n:=⟨.num n⟩
instance:Pow Term ℕ:=⟨Term.pow⟩
def Term.ev (x y z o:ℝ):Term→ ℝ
 | .X=>x
 | .Y=>y
 | .Z=>z
 | .U=>o
 | .num c=>c
 | .add f g=>f.ev x y z o+g.ev x y z o
 | .sub f g=>f.ev x y z o - g.ev x y z o
 | .mul f g=>f.ev x y z o*g.ev x y z o
 | .pow f n=>f.ev x y z o ^ n
def Term.pack (k A B C:ℕ):Term→ Diff
 | .X=>.unit (.atom k A B C ⟨1,0,0,0⟩)
 | .Y=>.unit (.atom k A B C ⟨0,1,0,0⟩)
 | .Z=>.unit (.atom k A B C ⟨0,0,1,0⟩)
 | .U=>.unit (.atom k A B C ⟨0,0,0,1⟩)
 | .num c=>.unit (.const c)
 | .add f g=>(f.pack k A B C).add (g.pack k A B C)
 | .sub f g=>(f.pack k A B C).sub (g.pack k A B C)
 | .mul f g=>(f.pack k A B C).mul (g.pack k A B C)
 | .pow f n=>(f.pack k A B C).pow n
lemma Term.sound (f:Term):Valid k A B C x y z o (f.ev x y z o) (f.pack k A B C):=by
 induction f with
 | X=>simpa [Term.ev,Term.pack,Box.mon] using
     (Valid.unit (Good.atom (k:=k) (A:=A) (B:=B) (C:=C) (x:=x) (y:=y) (z:=z) (o:=o) ⟨1,0,0,0⟩))
 | Y=>simpa [Term.ev,Term.pack,Box.mon] using
     (Valid.unit (Good.atom (k:=k) (A:=A) (B:=B) (C:=C) (x:=x) (y:=y) (z:=z) (o:=o) ⟨0,1,0,0⟩))
 | Z=>simpa [Term.ev,Term.pack,Box.mon] using
     (Valid.unit (Good.atom (k:=k) (A:=A) (B:=B) (C:=C) (x:=x) (y:=y) (z:=z) (o:=o) ⟨0,0,1,0⟩))
 | U=>simpa [Term.ev,Term.pack,Box.mon] using
     (Valid.unit (Good.atom (k:=k) (A:=A) (B:=B) (C:=C) (x:=x) (y:=y) (z:=z) (o:=o) ⟨0,0,0,1⟩))
 | num c=>exact Valid.unit (Good.const c)
 | add _ _ h g=>exact h.add g
 | sub _ _ h g=>exact h.sub g
 | mul _ _ h g=>exact h.mul g
 | pow _ n h=>exact h.pow n
end Packed.Four
namespace Packed.Four
def Term.raw (k A B C:ℕ):Term→ ℤ
 | .X=>(radix k:ℤ)
 | .Y=>(radix k:ℤ)^A
 | .Z=>(radix k:ℤ)^(A*B)
 | .U=>(radix k:ℤ)^(A*(B*C))
 | .num c=>c
 | .add f g=>f.raw k A B C+g.raw k A B C
 | .sub f g=>f.raw k A B C - g.raw k A B C
 | .mul f g=>f.raw k A B C*g.raw k A B C
 | .pow f n=>f.raw k A B C ^ n
def Diff.int (d:Diff):ℤ:=(d.p.val:ℤ)-d.q.val
lemma int_mul (d e:Diff):(d.mul e).int= d.int*e.int:=by
 simp only [Diff.mul,Diff.int,Pack.add,Pack.mul]
 push_cast;(clear * -;grobner -abstractProof)
lemma int_pow (d:Diff) (n:ℕ):(d.pow n).int= d.int^n:=by
 induction n with
 | zero=>simp [Diff.pow,Diff.unit,Diff.int,Pack.const]
 | succ n h=>rw [Diff.pow,int_mul,h,pow_succ]
lemma int_eq (f:Term) (k A B C:ℕ):
   f.raw k A B C=(f.pack k A B C).int:=by
 induction f with
 | add f g h i=>
   rw [Term.raw,Term.pack,h,i]
   simp only [Diff.int,Diff.add,Pack.add];push_cast;(clear * -;grobner -abstractProof)
 | sub f g h i=>
   rw [Term.raw,Term.pack,h,i]
   simp only [Diff.int,Diff.sub,Pack.add];push_cast;(clear * -;grobner -abstractProof)
 | mul f g h i=>rw [Term.raw,Term.pack,int_mul,h,i]
 | pow f n h=>rw [Term.raw,Term.pack,int_pow,h]
 | _=>simp [Term.raw,Term.pack,Diff.int,Diff.unit,Pack.atom,Pack.const,Box.code]
def marks (k n:ℕ):=((1 <<< ((k+1)*n))-1)/(radix k-1)*2^k
def Term.posTest (k A B C n:ℕ) (f:Term):=
 let d:=f.pack k A B C
 let g:=marks k n
 fits k A B C n d.p && fits k A B C n d.q &&
   ((((g:ℤ)+f.raw k A B C).toNat &&& g) == g)
lemma Term.nonneg {k A B C n:ℕ} {f:Term} {x y z o:ℝ}
   (hx:0≤ x) (hy:0≤ y) (hz:0≤ z) (ho:0≤ o)
   (h:f.posTest k A B C n= true):0≤ f.ev x y z o:=by
 obtain ⟨u,v,hu,hv,he⟩:=f.sound (k:=k) (A:=A) (B:=B) (C:=C) (x:=x) (y:=y) (z:=z) (o:=o)
 rw [he]
 apply sub_nonneg.mpr
 apply verified (n:=n) hx hy hz ho hu hv
 have hg:marks k n= guardWord k n:=by
   unfold marks guardWord radix
   rw [Nat.shiftLeft_eq,mul_comm 1,mul_one,pow_mul]
 simp only [Term.posTest,int_eq,hg,Diff.int] at h
 have hr (u v w:ℕ):((u:ℤ)+((v:ℤ)-w)).toNat= u+v-w:=by omega
 simpa only [hr,check] using h
end Packed.Four
namespace Packed.Four
def Term.span:Term→ Box
 | .X=>⟨1,0,0,0⟩
 | .Y=>⟨0,1,0,0⟩
 | .Z=>⟨0,0,1,0⟩
 | .U=>⟨0,0,0,1⟩
 | .num _=>⟨0,0,0,0⟩
 | .add f g | .sub f g=>f.span.join g.span
 | .mul f g=>f.span.add g.span
 | .pow f n=>⟨n*f.span.i,n*f.span.j,n*f.span.l,n*f.span.r⟩
def Term.size:Term→ ℕ
 | .num c=>c
 | .add f g | .sub f g=>f.size+g.size
 | .mul f g=>f.size*g.size
 | .pow f n=>f.size ^ n
 | _=>1
def Term.quick (k A B C n:ℕ) (f:Term):Bool:=
 let g:=marks k n
 fits k A B C n ⟨f.span,f.size,0⟩ &&
   ((((g:ℤ)+f.raw k A B C).toNat &&& g) == g)
end Packed.Four
namespace Packed.Four
def Tracks (d:Diff) (m:Box) (u:ℕ):Prop:=
 d.p.deg.le m∧d.q.deg.le m∧d.p.count+d.q.count=u
lemma Box.le.jj {a b m n:Box} (h:a.le m) (g:b.le n):(a.join b).le (m.join n):=
 ⟨max_le_max h.1 g.1,max_le_max h.2.1 g.2.1,max_le_max h.2.2.1 g.2.2.1,max_le_max h.2.2.2 g.2.2.2⟩
lemma Box.le.jm {a b c d m n:Box} (h:a.le m) (g:b.le n) (r:c.le m) (t:d.le n):
   ((a.add b).join (c.add d)).le (m.add n):=
 ⟨max_le (Nat.add_le_add h.1 g.1) (Nat.add_le_add r.1 t.1),
   max_le (Nat.add_le_add h.2.1 g.2.1) (Nat.add_le_add r.2.1 t.2.1),
   max_le (Nat.add_le_add h.2.2.1 g.2.2.1) (Nat.add_le_add r.2.2.1 t.2.2.1),
   max_le (Nat.add_le_add h.2.2.2 g.2.2.2) (Nat.add_le_add r.2.2.2 t.2.2.2)⟩
lemma tracks_mul {a b:Diff} {m n:Box} {x y:ℕ}
   (ha:Tracks a m x) (hb:Tracks b n y):Tracks (a.mul b) (m.add n) (x*y):=by
 refine ⟨ha.1.jm hb.1 ha.2.1 hb.2.1,ha.1.jm hb.2.1 ha.2.1 hb.1,?_⟩
 simp only [Diff.mul,Pack.add,Pack.mul,←ha.2.2,←hb.2.2];(clear * -;grobner -abstractProof)
lemma tracks (f:Term) (k A B C:ℕ):
   Tracks (f.pack k A B C) f.span f.size:=by
 induction f with
 | add f g h i=>
   rw [Term.pack,Term.span,Term.size]
   refine ⟨h.1.jj i.1,h.2.1.jj i.2.1,?_⟩
   simp only [Diff.add,Pack.add,←h.2.2,←i.2.2];(clear * -;grobner -abstractProof)
 | sub f g h i=>
   rw [Term.pack,Term.span,Term.size]
   refine ⟨h.1.jj i.2.1,h.2.1.jj i.1,?_⟩
   simp only [Diff.sub,Pack.add,←h.2.2,←i.2.2];(clear * -;grobner -abstractProof)
 | mul f g h i=>rw [Term.pack,Term.size,Term.span]; exact tracks_mul h i
 | pow f n h=>
   rw [Term.pack,Term.size,Term.span]
   induction n with
   | zero=>simp [Tracks,Diff.pow,Diff.unit,Pack.const,Box.le]
   | succ n ih=>
     rw [Diff.pow,pow_succ]
     simpa only [Box.add,Nat.succ_mul] using tracks_mul ih h
 | _=>simp [Term.pack,Term.span,Term.size,Tracks,Diff.unit,Pack.const,Pack.atom,Box.le]
lemma quick_sound {k A B C n:ℕ} (f:Term) (h:f.quick k A B C n=true):
   f.posTest k A B C n=true:=by
 have z:=tracks f k A B C
 simp only [Term.posTest,Term.quick,Bool.and_eq_true] at h ⊢
 refine ⟨⟨?_,?_⟩,h.2⟩
 all_goals
   have h1:=h.1
   simp only [fits,decide_eq_true_eq] at h1 ⊢
   unfold Tracks Box.le at z
   refine ⟨by omega,by omega,by omega,lt_of_le_of_lt ?_ h1.2.2.2.1,by omega⟩
   unfold Box.code
   exact Nat.add_le_add (by omega)
     (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega)
       (Nat.mul_le_mul_left _ (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega))))))
end Packed.Four
namespace Packed.Four
def Term.fast (k A B C:ℕ):Term→ ℤ:=
 Term.rec (motive:=fun _=>ℤ) ↑(radix k) ↑(1 <<< ((k+1)*A):ℕ)
   ↑(1 <<< ((k+1)*(A*B)):ℕ) ↑(1 <<< ((k+1)*(A*B*C)):ℕ) (fun c=>c)
   (fun _ _ x y=>x+y) (fun _ _ x y=>x-y) (fun _ _ x y=>x*y) (fun _ n x=>x^n)
def Term.bound:Term→ ℕ:=
 Term.rec (motive:=fun _=>ℕ) 1 1 1 1 id (fun _ _ x y=>x+y)
   (fun _ _ x y=>x+y) (fun _ _ x y=>x*y) (fun _ n x=>x^n)
def Term.shape:Term→ Box:=
 Term.rec (motive:=fun _=>Box) ⟨1,0,0,0⟩ ⟨0,1,0,0⟩ ⟨0,0,1,0⟩ ⟨0,0,0,1⟩
   (fun _=>⟨0,0,0,0⟩) (fun _ _ x y=>x.join y) (fun _ _ x y=>x.join y)
   (fun _ _ x y=>x.add y) (fun _ n a=>⟨n*a.i,n*a.j,n*a.l,n*a.r⟩)
def Term.bench (k A B C n:ℕ) (f:Term):Bool:=
 let g:=marks k n
 fits k A B C n ⟨f.shape,f.bound,0⟩ &&
   ((((g:ℤ)+f.fast k A B C).toNat &&& g) == g)
end Packed.Four
namespace Packed.Four
lemma bench_sound {k A B C n:ℕ} (f:Term) (h:f.bench k A B C n= true):
   f.quick k A B C n= true:=by
 have eq:f.shape=f.span∧f.bound=f.size∧f.fast k A B C=f.raw k A B C:=by
   clear h
   induction f with
   | add a b ih ig | sub a b ih ig | mul a b ih ig=>
     simp only [Term.span,Term.size,Term.raw]
     rw [← ih.1,← ih.2.1,← ih.2.2,← ig.1,← ig.2.1,← ig.2.2]; exact ⟨rfl,rfl,rfl⟩
   | pow a m ih=>
     simp only [Term.span,Term.size,Term.raw]
     rw [← ih.1,← ih.2.1,← ih.2.2]; exact ⟨rfl,rfl,rfl⟩
   | _=>
     simp [Term.shape,Term.span,Term.bound,Term.size,Term.fast,Term.raw,
       Nat.shiftLeft_eq,radix,pow_mul,mul_assoc]
 simpa only [Term.bench,eq.1,eq.2.1,eq.2.2,Term.quick] using h
end Packed.Four
namespace Packed.Four
lemma Term.acceptable {k A B C n:ℕ} {f:Term} {x y z o:ℝ} (hx:0≤ x) (hy:0≤ y) (hz:0≤ z) (ho:0≤ o) (h:f.bench k A B C n= true):0≤ f.ev x y z o:=Term.nonneg hx hy hz ho (quick_sound _ (bench_sound _ h))
end Packed.Four
end HalfOrder
namespace HalfOrder
namespace Packed.Four
def ti (a:ℤ):Term:=.sub (.num a.toNat) (.num (-a).toNat)
structure Seg where
 a:ℕ
 b:ℕ
def Seg.num (s:Seg) (v:Term):=Term.num s.a+Term.num (s.a+1)*v
def Seg.den (s:Seg) (v:Term):=Term.num s.b*(1+v)
def Seg.has (s:Seg) (x:ℝ):Prop:=0 < s.b∧(s.a:ℝ)≤ s.b*x∧s.b*x < s.a+1
lemma Seg.repr {s:Seg} {x:ℝ} (h:s.has x):
   ∃ w:ℝ,0≤ w∧0 < (s.b:ℝ)*(1+w)∧
     (s.a:ℝ)+(s.a+1:ℕ)*w=x*(s.b*(1+w)):=by
 obtain ⟨hb,ha,hc⟩:=h
 have hd:=sub_pos.mpr hc
 refine ⟨(s.b*x-s.a)/(s.a+1-s.b*x),div_nonneg (sub_nonneg.mpr ha) hd.le,?_,?_⟩
 · have h₁:=sub_nonneg.mpr ha
   positivity
 · push_cast;field_simp;(clear * -;grobner -abstractProof)
end Packed.Four
namespace Packed.Four
variable {x y z u:ℝ}
lemma ev_add (a b:Term):(a+b).ev x y z u=a.ev x y z u+b.ev x y z u:=rfl
lemma ev_sub (a b:Term):(a-b).ev x y z u=a.ev x y z u - b.ev x y z u:=rfl
lemma ev_mul (a b:Term):(a*b).ev x y z u=a.ev x y z u*b.ev x y z u:=rfl
lemma ev_pow (a:Term) (n:ℕ):(a^n).ev x y z u=(a.ev x y z u)^n:=rfl
lemma ev_lit (n:ℕ):(OfNat.ofNat n:Term).ev x y z u=(n:ℝ):=rfl
lemma ev_ti (n:ℤ):(ti n).ev x y z u=(n:ℝ):=by
 change (n.toNat:ℝ)-(-n).toNat=(n:ℝ)
 exact_mod_cast (show (n.toNat:ℤ)-(-n).toNat=n by omega)
end Packed.Four
end HalfOrder
namespace HalfOrder.Packed.Four
structure RR where
 n:Term
 d:ℕ
 i:ℕ
 j:ℕ
 l:ℕ
 r:ℕ
 hd:0 < d:=by decide
namespace RR
def pad (a:Term) (k:ℕ) (b:Term):=if k=0 then a else a*b^k
def up (a:RR) (d i j l r:ℕ) :=
 let q:=d/a.d
 pad (pad (pad (pad (if q=1 then a.n else a.n*Term.num q) (i-a.i) (1+Term.X)) (j-a.j) (1+Term.Y))
   (l-a.l) (1+Term.Z)) (r-a.r) (1+Term.U)

def bin (op:Term→ Term→ Term) (a b:RR):RR :=
 let d:=Nat.lcm a.d b.d
 let i:=max a.i b.i
 let j:=max a.j b.j
 let l:=max a.l b.l
 let r:=max a.r b.r
 ⟨op (a.up d i j l r) (b.up d i j l r),d,i,j,l,r,Nat.lcm_pos a.hd b.hd⟩
instance:Add RR:=⟨bin (·+·)⟩
instance:Sub RR:=⟨bin (·-·)⟩
instance:Mul RR:=⟨fun a b => ⟨a.n*b.n,a.d*b.d,a.i+b.i,a.j+b.j,a.l+b.l,a.r+b.r,Nat.mul_pos a.hd b.hd⟩⟩
instance:Pow RR ℕ:=⟨fun a m => ⟨a.n^m,a.d^m,a.i*m,a.j*m,a.l*m,a.r*m,pow_pos a.hd _⟩⟩
instance (m:ℕ):OfNat RR m:=⟨⟨.num m,1,0,0,0,0,by decide⟩⟩
def rat (k:ℤ) (d:ℕ) (h:0 < d:=by decide):RR:=⟨ti k,d,0,0,0,0,h⟩

structure At where
 x:ℝ
 y:ℝ
 z:ℝ
 o:ℝ
 hx:0≤ x
 hy:0≤ y
 hz:0≤ z
 ho:0≤ o
variable {p:At}
def den (p:At) (d i j l r:ℕ):=(d:ℝ)*(1+p.x)^i*(1+p.y)^j*(1+p.z)^l*(1+p.o)^r
def ev (p:At) (a:RR):=a.n.ev p.x p.y p.z p.o/den p a.d a.i a.j a.l a.r
lemma dpos {d i j l r:ℕ} (h:0 < d):0 < den p d i j l r:=by
 have hx:=p.hx
 have hy:=p.hy
 have hz:=p.hz
 have ho:=p.ho
 unfold den; positivity
lemma pad_ev (a b:Term) (k:ℕ):
   (pad a k b).ev p.x p.y p.z p.o=a.ev p.x p.y p.z p.o*(b.ev p.x p.y p.z p.o)^k:=by
 unfold pad;split
 · simp_all
 rfl
lemma up_ev {a:RR} {d i j l r:ℕ}
   (hd:a.d ∣ d) (hi:a.i≤ i) (hj:a.j≤ j) (hl:a.l≤ l) (hr:a.r≤ r):
   (a.up d i j l r).ev p.x p.y p.z p.o=ev p a*den p d i j l r:=by
 let q:=d/a.d
 have hq:(q:ℝ)*a.d=d:=by exact_mod_cast Nat.div_mul_cancel hd
 have e:(if q=1 then a.n else a.n*Term.num q).ev p.x p.y p.z p.o=a.n.ev p.x p.y p.z p.o*q:=by
   split
   · simp_all
   rfl
 unfold up
 rw [pad_ev,pad_ev,pad_ev,pad_ev,e]
 have h0:=dpos (p:=p) (i:=a.i) (j:=a.j) (l:=a.l) (r:=a.r) a.hd
 unfold ev;field_simp
 change a.n.ev _ _ _ _ * (q:ℝ)*((↑(1:ℕ):ℝ)+p.x)^(i-a.i)*((↑(1:ℕ):ℝ)+p.y)^(j-a.j) *
   ((↑(1:ℕ):ℝ)+p.z)^(l-a.l)*((↑(1:ℕ):ℝ)+p.o)^(r-a.r) * _= _
 simp only [den,Nat.cast_one]
 rw [← hq,show i=i-a.i+a.i by omega,show j=j-a.j+a.j by omega,
   show l=l-a.l+a.l by omega,show r=r-a.r+a.r by omega]
 simp only [Nat.add_sub_cancel,pow_add]; (clear * -;grobner -abstractProof)
lemma add_ev (a b:RR):ev p (a+b)=ev p a+ev p b:=by
 have h:=dpos (p:=p) (i:=max a.i b.i) (j:=max a.j b.j) (l:=max a.l b.l) (r:=max a.r b.r) (Nat.lcm_pos a.hd b.hd)
 change ((a.up _ _ _ _ _).ev _ _ _ _+(b.up _ _ _ _ _).ev _ _ _ _)/_= _
 rw [up_ev (Nat.dvd_lcm_left _ _)  (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
   up_ev (Nat.dvd_lcm_right _ _)  (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)]
 exact (div_eq_iff h.ne').mpr (add_mul ..).symm
lemma sub_ev (a b:RR):ev p (a-b)=ev p a-ev p b:=by
 have h:=dpos (p:=p) (i:=max a.i b.i) (j:=max a.j b.j) (l:=max a.l b.l) (r:=max a.r b.r) (Nat.lcm_pos a.hd b.hd)
 change ((a.up _ _ _ _ _).ev _ _ _ _-(b.up _ _ _ _ _).ev _ _ _ _)/_= _
 rw [up_ev (Nat.dvd_lcm_left _ _)  (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _),
   up_ev (Nat.dvd_lcm_right _ _)  (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)]
 exact (div_eq_iff h.ne').mpr (sub_mul ..).symm
lemma mul_ev (a b:RR):ev p (a*b)=ev p a*ev p b:=by
 unfold ev
 change (a.n.ev _ _ _ _*b.n.ev _ _ _ _)/den p (a.d*b.d) (a.i+b.i) (a.j+b.j) (a.l+b.l) (a.r+b.r)=_
 rw [div_mul_div_comm]
 congr 1
 simp only [den,Nat.cast_mul,pow_add];(clear * -;grobner -abstractProof)
lemma pow_ev (a:RR) (m:ℕ):ev p (a^m)=ev p a^m:=by
 unfold ev
 change a.n.ev _ _ _ _ ^m/den p (a.d^m) (a.i*m) (a.j*m) (a.l*m) (a.r*m)=_
 simp only [div_pow,den,Nat.cast_pow,pow_mul,mul_pow]
lemma num_ev (m:ℕ):ev p (OfNat.ofNat m)=(m:ℝ):=by
 change (m:ℝ)/den p 1 0 0 0 0=_
 simp [den]
lemma rat_ev (m:ℤ) (d:ℕ) (h:0 < d):ev p (rat m d h)=(m:ℝ)/d:=by
 simp [ev,rat,den,ev_ti]
def test (k:ℕ) (a:RR) :=
 let d:=a.n.shape
 let i:=d.i+1
 let j:=d.j+1
 let l:=d.l+1
 a.n.bench k i j l (i*j*l*(d.r+1))
lemma test_ok {a:RR} {k:ℕ} (h:test k a=true):0≤ ev p a :=
 div_nonneg (Term.acceptable p.hx p.hy p.hz p.ho h) (dpos a.hd).le
end RR
end HalfOrder.Packed.Four
namespace HalfOrder.Packed.Four
structure Cell where
 m:Seg
 x:Seg
 v:Seg
 r:Seg
def Cell.has (b:Cell) (m x v r:ℝ):Prop:=
 b.m.has m∧b.x.has x∧b.v.has v∧b.r.has r

def Seg.left (s:Seg):Seg:=⟨2*s.a,2*s.b⟩
def Seg.right (s:Seg):Seg:=⟨2*s.a+1,2*s.b⟩

private lemma Seg.split {s:Seg} {x:ℝ} (h:s.has x) :
   s.left.has x∨s.right.has x:=by
 obtain ⟨hb,ha,hc⟩:=h
 have h₂:0 < 2*s.b:=by omega
 simp only [Seg.left,Seg.right,Seg.has,h₂,true_and]
 push_cast
 rcases lt_or_ge (s.b*x) (s.a+1/2) with h|h
 · left;constructor<;>grind_linarith -abstractProof
 · right;constructor<;>grind_linarith -abstractProof

def Cell.root:Cell:=⟨⟨0,1⟩,⟨0,1⟩,⟨0,1⟩,⟨0,1⟩⟩

def Cell.cut (b:Cell) (f:Seg→ Seg):ℕ→ Cell
 | 0 => {b with m:=f b.m}
 | 1 => {b with x:=f b.x}
 | 2 => {b with v:=f b.v}
 | _ => {b with r:=f b.r}

private lemma Cell.split {b:Cell} {m x v r:ℝ} (i:ℕ) (h:b.has m x v r) :
   (b.cut Seg.left i).has m x v r∨(b.cut Seg.right i).has m x v r:=by
 obtain ⟨hm,hx,hv,hr⟩:=h
 match i with
 | 0 =>
   rcases Seg.split hm with e|e
   · exact .inl ⟨e,hx,hv,hr⟩
   · exact .inr ⟨e,hx,hv,hr⟩
 | 1 =>
   rcases Seg.split hx with e|e
   · exact .inl ⟨hm,e,hv,hr⟩
   · exact .inr ⟨hm,e,hv,hr⟩
 | 2 =>
   rcases Seg.split hv with e|e
   · exact .inl ⟨hm,hx,e,hr⟩
   · exact .inr ⟨hm,hx,e,hr⟩
 | _+3 =>
   rcases Seg.split hr with e|e
   · exact .inl ⟨hm,hx,hv,e⟩
   · exact .inr ⟨hm,hx,hv,e⟩

def Cover (f:ℕ→ Cell→ Bool) (b:Cell) :=
 ∀ m x v r:ℝ, b.has m x v r→ ∃ (k:ℕ) (d:Cell), d.has m x v r∧f k d=true

private lemma Cover.leaf {f:ℕ→ Cell→ Bool} {b:Cell} {k:ℕ} (h:f k b=true) :
   Cover f b:=fun _ _ _ _ e => ⟨k,b,e,h⟩

private lemma Cover.both {b:Cell} {f:ℕ→ Cell→ Bool} (i:ℕ)
   (l:Cover f (b.cut Seg.left i)) (r:Cover f (b.cut Seg.right i)):Cover f b:=by
 intro m x v u h
 rcases Cell.split i h with hl|hr
 · exact l _ _ _ _ hl
 · exact r _ _ _ _ hr
open Filter Topology Set
private lemma close4 {g:ℝ→ ℝ→ ℝ→ ℝ→ ℝ} {c q v r:ℝ}
   (hc:c ∈ Icc (0:ℝ) 1) (hq:q ∈ Icc (0:ℝ) 1) (hv:v ∈ Icc (0:ℝ) 1)
   (hr:r ∈ Icc (0:ℝ) 1)
   (hct:ContinuousAt (fun w => g (w*c) (w*q) (w*v) (w*r)) 1)
   (h:∀ c q v r, Cell.root.has c q v r→ 0≤ g c q v r) :
   0≤ g c q v r:=by
 have t:=hct.continuousWithinAt (s:=Iio (1:ℝ))
 have lim:∀ᶠ a in 𝓝[<] (1:ℝ), 0≤ g (a*c) (a*q) (a*v) (a*r):=by
   filter_upwards [Ico_mem_nhdsLT (a:=(0:ℝ)) (by norm_num:(0:ℝ) < 1)] with a ha
   have hh {b:ℝ} (hb:b ∈ Icc (0:ℝ) 1):Seg.has ⟨0,1⟩ (a*b):=by
     have h₀:=mul_nonneg ha.1 hb.1
     have h₁:=lt_of_le_of_lt (mul_le_of_le_one_right ha.1 hb.2) ha.2
     simpa [Seg.has] using And.intro h₀ h₁
   exact h _ _ _ _ ⟨hh hc,hh hq,hh hv,hh hr⟩
 simpa using ge_of_tendsto t lim


structure PP where
 run:RR→ RR→ RR→ RR→ RR
 atR:ℝ→ ℝ→ ℝ→ ℝ→ ℝ
 link:∀ (p:RR.At) (a b c d:RR), RR.ev p (run a b c d) =
   atR (RR.ev p a) (RR.ev p b) (RR.ev p c) (RR.ev p d)
 cont:∀ a b c d:ℝ, ContinuousAt (fun w=>atR (w*a) (w*b) (w*c) (w*d)) 1
namespace PP
def A:PP:=⟨fun a b c d=>a,fun a b c d=>a,by intros;rfl,by intros;fun_prop⟩
def B:PP:=⟨fun a b c d=>b,fun a b c d=>b,by intros;rfl,by intros;fun_prop⟩
def C:PP:=⟨fun a b c d=>c,fun a b c d=>c,by intros;rfl,by intros;fun_prop⟩
def D:PP:=⟨fun a b c d=>d,fun a b c d=>d,by intros;rfl,by intros;fun_prop⟩
instance:Add PP:=⟨fun u v=>⟨fun a b c d=>u.run a b c d+v.run a b c d,
 fun a b c d=>u.atR a b c d+v.atR a b c d,
 fun p a b c d=>by rw [RR.add_ev,u.link,v.link],
 fun a b c d=>(u.cont a b c d).add (v.cont a b c d)⟩⟩
instance:Sub PP:=⟨fun u v=>⟨fun a b c d=>u.run a b c d-v.run a b c d,
 fun a b c d=>u.atR a b c d-v.atR a b c d,
 fun p a b c d=>by rw [RR.sub_ev,u.link,v.link],
 fun a b c d=>(u.cont a b c d).sub (v.cont a b c d)⟩⟩
instance:Mul PP:=⟨fun u v=>⟨fun a b c d=>u.run a b c d*v.run a b c d,
 fun a b c d=>u.atR a b c d*v.atR a b c d,
 fun p a b c d=>by rw [RR.mul_ev,u.link,v.link],
 fun a b c d=>(u.cont a b c d).mul (v.cont a b c d)⟩⟩

instance:Pow PP ℕ:=⟨fun u n=>⟨fun a b c d=>(u.run a b c d)^n,fun a b c d=>(u.atR a b c d)^n,
 fun p a b c d=>by rw [RR.pow_ev,u.link],fun a b c d=>(u.cont a b c d).pow n⟩⟩
def nat (n:ℕ):PP:=⟨fun _ _ _ _=>OfNat.ofNat n,fun _ _ _ _=>(n:ℝ),
 fun _ _ _ _ _=>RR.num_ev n,by intros;exact continuousAt_const⟩
instance (n:ℕ):OfNat PP n:=⟨nat n⟩
def rat (n:ℤ) (d:ℕ) (h:0 < d:=by decide):PP :=
 ⟨fun _ _ _ _=>RR.rat n d h,fun _ _ _ _=>(n:ℝ)/d,
   fun _ _ _ _ _=>RR.rat_ev n d h,by intros;exact continuousAt_const⟩
def sample (s:Seg) (v:Term) (i j l r:ℕ):RR :=
 ⟨s.num v,s.b-1+1,i,j,l,r,Nat.succ_pos _⟩
def frame (f:PP) (b:Cell) :=
 f.run (sample b.m .X 1 0 0 0) (sample b.x .Y 0 1 0 0)
   (sample b.v .Z 0 0 1 0) (sample b.r .U 0 0 0 1)
def check (f:PP) (k:ℕ) (b:Cell):=RR.test k (f.frame b)
lemma via {c q v r:ℝ} {b:Cell} (h:b.has c q v r) :
   ∃ p:RR.At, ∀ f:PP, RR.ev p (f.frame b)=f.atR c q v r:=by
 obtain ⟨ha,hb,hc,hd⟩:=h
 obtain ⟨x,hx,ux,ex⟩:=Seg.repr ha
 obtain ⟨y,hy,uy,ey⟩:=Seg.repr hb
 obtain ⟨z,hz,uz,ez⟩:=Seg.repr hc
 obtain ⟨o,ho,uo,eo⟩:=Seg.repr hd
 let p:RR.At:=⟨x,y,z,o,hx,hy,hz,ho⟩
 refine ⟨p,fun f=>?_⟩
 rw [frame,f.link]
 congr 1
 · change ((b.m.a:ℝ)+(b.m.a+1:ℕ)*x)/RR.den p (b.m.b-1+1) 1 0 0 0=c
   rw [Nat.sub_add_cancel ha.1]
   simpa [RR.den,p] using (div_eq_iff ux.ne').mpr ex
 · change ((b.x.a:ℝ)+(b.x.a+1:ℕ)*y)/RR.den p (b.x.b-1+1) 0 1 0 0=q
   rw [Nat.sub_add_cancel hb.1]
   simpa [RR.den,p] using (div_eq_iff uy.ne').mpr ey
 · change ((b.v.a:ℝ)+(b.v.a+1:ℕ)*z)/RR.den p (b.v.b-1+1) 0 0 1 0=v
   rw [Nat.sub_add_cancel hc.1]
   simpa [RR.den,p] using (div_eq_iff uz.ne').mpr ez
 · change ((b.r.a:ℝ)+(b.r.a+1:ℕ)*o)/RR.den p (b.r.b-1+1) 0 0 0 1=r
   rw [Nat.sub_add_cancel hd.1]
   simpa [RR.den,p] using (div_eq_iff uo.ne').mpr eo

lemma checked {f:PP} {c q v r:ℝ}
   (hc:c ∈ Icc (0:ℝ) 1) (hq:q ∈ Icc (0:ℝ) 1) (hv:v ∈ Icc (0:ℝ) 1)
   (hr:r ∈ Icc (0:ℝ) 1) (h:Cover f.check Cell.root):0≤ f.atR c q v r:=by
 apply close4 hc hq hv hr (f.cont c q v r)
 intro a b d e he
 obtain ⟨k,u,hu,hk⟩:=h a b d e he
 obtain ⟨p,hp⟩:=via hu
 rw [← hp]
 exact RR.test_ok hk
end PP
end HalfOrder.Packed.Four
namespace HalfOrder.Packed.Four
open Set
private lemma tangent5 {a t:ℝ} (ha:0≤ a) (ht:0≤ t) :
   5*a^4*t-4*a^5≤ t^5:=by
 have h:0≤(t-a)^2*(t^3+2*a*t^2+3*a^2*t+4*a^3):=by positivity
 linarith only [h]

private lemma corner5 {e f w a b t:ℝ} (ht:0≤ t) (ha:0≤ a) (hb:a < b)
   (hl:f+5*w*a^4≤0) (hr:0≤ f+5*w*b^4)
   (he:0≤5*(b^4-a^4)*e+4*(b^5-a^5)*f+20*a^4*b^4*(b-a)*w) :
   0≤ e+f*t+w*t^5:=by
 have hu:0 < 5*(b^4-a^4):=by
   have:=sub_pos.mpr (pow_lt_pow_left₀ hb ha (by decide:(4:ℕ) ≠ 0))
   positivity
 apply nonneg_of_mul_nonneg_right _ hu
 have:0≤ -(f+5*w*a^4):=neg_nonneg.mpr hl
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) he+(f+5*w*b^4)*tangent5 ha ht +
   (-(f+5*w*a^4))*tangent5 (ha.trans hb.le) ht


def checkVertex (k:ℕ) (B:Cell) (p:PP × PP × PP) (a b c:ℕ) :=
 let d:=((p.1+p.2.1+p.2.2).frame B).n.shape
 let i:=d.i+1
 let j:=d.j+1
 let l:=d.l+1
 ((PP.nat a*p.1+PP.nat b*p.2.1+PP.nat c*p.2.2).frame B).n.bench k i j l (i*j*l*(d.r+1))
def slopeChecks (g:ℕ→ ℕ→ ℕ→ Bool) (d:ℕ):ℕ→ ℕ→ ℕ→ Bool
 | 0,_,_=>false
 | n+1,a,q=>
   let b:=q%1024
   decide (a<b) && g (5*(b^4-a^4)*d^5) (4*(b^5-a^5)*d^4) (20*a^4*b^4*(b-a)) &&
     (b==d || slopeChecks g d n b (q/1024))
def tangents (p:PP × PP × PP) (k:ℕ) (B:Cell) :=
 let g:=checkVertex (k%1024) B p
 g 1 0 0 && g 1 1 1 && decide (0 < k/1024%1024) &&
   slopeChecks g (k/1024%1024) 12 0 (k/1048576)
lemma slope_ok {e f w t:ℝ} (ht:0≤ t) {g:ℕ→ ℕ→ ℕ→ Bool}
   (test:∀ {i j k:ℕ},g i j k=true→ 0≤(i:ℝ)*e+j*f+k*w)
   {d:ℕ} (hd:0<d) {n a q:ℕ} (h:slopeChecks g d n a q=true)
   (ha:f+5*w*((a:ℝ)/d)^4≤0):
   0≤ e+f*t+w*t^5∨f+5*w≤0:=by
 induction n generalizing a q with
 | zero=>contradiction
 | succ n ih=>
   let b:=q%1024
   simp only [slopeChecks,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
   obtain ⟨⟨hab,hc⟩,h⟩:=h
   change a<b at hab
   have hd':0 < (d:ℝ):=by positivity
   rcases le_total 0 (f+5*w*((b:ℝ)/d)^4) with hb|hb
   · left
     refine corner5 ht (by positivity) ((div_lt_div_iff_of_pos_right hd').mpr (by exact_mod_cast hab)) ha hb ?_
     have hu:0≤((5*(b^4-a^4)*d^5:ℕ):ℝ)*e+((4*(b^5-a^5)*d^4:ℕ):ℝ)*f+((20*a^4*b^4*(b-a):ℕ):ℝ)*w:=test hc
     rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left hab.le _)] at hu
     push_cast [Nat.cast_sub (Nat.pow_le_pow_left hab.le _),Nat.cast_sub hab.le] at hu
     apply nonneg_of_mul_nonneg_right _ (pow_pos hd' 9)
     field_simp
     linear_combination hu
   rcases h with h|h
   · change b=d at h
     right
     simpa only [h,div_self hd'.ne',one_pow,mul_one] using hb
   exact ih h hb
lemma verts {x y z u:ℝ} (hx:x ∈ Icc (0:ℝ) 1) (hy:y ∈ Icc (0:ℝ) 1)
   (hz:z ∈ Icc (0:ℝ) 1) (hu:u ∈ Icc (0:ℝ) 1)
   {p:PP × PP × PP} {t:ℝ} (ht:0≤ t) (ht':t≤1)
   (h:Cover (tangents p) Cell.root) :
   0≤ p.1.atR x y z u+p.2.1.atR x y z u*t+p.2.2.atR x y z u*t^5:=by
 apply close4 (g:=fun i j l o=>p.1.atR i j l o+p.2.1.atR i j l o*t+p.2.2.atR i j l o*t^5) hx hy hz hu
   (((p.1.cont x y z u).add ((p.2.1.cont x y z u).mul continuousAt_const)).add
     ((p.2.2.cont x y z u).mul continuousAt_const))
 intro i j l o hh
 obtain ⟨k,m,h₁,h₂⟩:=h i j l o hh
 obtain ⟨q,hq⟩:=PP.via h₁
 let e:=p.1.atR i j l o
 let f:=p.2.1.atR i j l o
 let w:=p.2.2.atR i j l o
 change 0≤ e+f*t+w*t^5
 have test {a b c:ℕ} (hp:checkVertex (k%1024) m p a b c=true):
     0≤ a*e+b*f+c*w:=by
   let g:=PP.nat a*p.1+PP.nat b*p.2.1+PP.nat c*p.2.2
   change 0≤ g.atR i j l o
   rw [← hq]
   exact div_nonneg (Term.acceptable q.hx q.hy q.hz q.ho hp) (RR.dpos (g.frame m).hd).le
 clear_value e f w
 simp only [tangents,Bool.and_eq_true,decide_eq_true_eq] at h₂
 obtain ⟨⟨⟨h0,h1⟩,hd⟩,h₂⟩:=h₂
 have he:0≤ e:=by simpa using test h0
 have he':0≤ e+f+w:=by simpa using test h1
 rcases le_total w 0 with hw|hw
 · have ht5:t^5≤ t:=pow_le_of_le_one ht ht' (by decide)
   have:0≤ -w:=neg_nonneg.mpr hw
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-t)*he+t*he'+(-w)*ht5
 rcases le_total 0 f with hf|hf
 · positivity
 rcases slope_ok ht (@test) hd h₂ (by simpa) with h|h
 · exact h
 have hn:=neg_nonneg.mpr h
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) he'+w*tangent5 zero_le_one ht+(-(f+5*w))*ht'
end HalfOrder.Packed.Four
namespace HalfOrder.OrderStep.Middle
open Packed.Four Set
variable {a b c d:ℝ}
lemma ea (x y:PP):(x+y).atR a b c d=x.atR a b c d+y.atR a b c d:=rfl
lemma es (x y:PP):(x-y).atR a b c d=x.atR a b c d-y.atR a b c d:=rfl
lemma em (x y:PP):(x*y).atR a b c d=x.atR a b c d*y.atR a b c d:=rfl
lemma ep (x:PP) (i:ℕ):(x^i).atR a b c d=(x.atR a b c d)^i:=rfl
lemma en (i:ℕ):(OfNat.ofNat i:PP).atR a b c d=(i:ℝ):=rfl
def rotate (p:PP):PP :=
 ⟨fun a b c d=>p.run a b d c,fun a b c d=>p.atR a b d c,
   fun w a b c d=>p.link w a b d c,fun a b c d=>p.cont a b d c⟩
def triCheck (j:ℕ) (p:PP × PP × PP) :=
 let q:=p
 if j=1 then tangents (rotate q.1,rotate q.2.1,rotate q.2.2) else tangents q
lemma triValid {a b c d t:ℝ} {j:ℕ} {p:PP × PP × PP}
   (ha:a ∈ Icc (0:ℝ) 1) (hb:b ∈ Icc (0:ℝ) 1) (hc:c ∈ Icc (0:ℝ) 1)
   (hd:d ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1)
   (h:Cover (triCheck j p) Cell.root) :
   0≤ p.1.atR a b c d+p.2.1.atR a b c d*t+p.2.2.atR a b c d*t^5:=by
 let q:=p
 have k:0≤ q.1.atR a b c d+q.2.1.atR a b c d*t+q.2.2.atR a b c d*t^5:=by
   simp only [triCheck] at h
   split at h
   · exact verts (p:=(rotate q.1,rotate q.2.1,rotate q.2.2)) ha hb hd hc ht.1 ht.2 h
   exact verts (p:=q) ha hb hc hd ht.1 ht.2 h
 exact k
end HalfOrder.OrderStep.Middle
namespace HalfOrder.OrderStep.Middle
open Packed.Four Set
abbrev Tab:=List (ℤ × ℕ × ℕ × ℕ)
def tabV:Tab:=[
 (75713005,0,0,0),(19476734,0,1,0),(9212602,0,2,0),(6157548,0,3,0),
 (-3850070,0,4,0),(9062428,1,0,0),(6958854,1,1,0),(8504403,1,2,0),
 (3083490,1,3,0),(5352136,2,0,0),(4172986,2,1,0),(1517948,2,2,0),
 (-1485167,3,0,0),(2049795,3,1,0),(-6399495,4,0,0),(13350,5,0,0),
 (6978978,0,0,1),(-8117552,0,1,1),(-7595191,0,2,1),(3873199,0,3,1),
 (2174474,0,4,1),(-5848470,1,0,1),(6041332,1,1,1),(13892395,1,2,1),
 (1235951,1,3,1),(-7761478,2,0,1),(1354438,2,1,1),(203376,2,2,1),
 (5293512,3,0,1),(2786478,3,1,1),(881623,4,0,1),(844022,5,0,1),
 (6276911,0,0,2),(9036142,0,1,2),(7125195,0,2,2),(2148548,0,3,2),
 (2422035,0,4,2),(-1710864,1,0,2),(-5316969,1,1,2),(3416092,1,2,2),
 (365278,1,3,2),(-6821858,2,0,2),(2904626,2,1,2),(-1321820,2,2,2),
 (-1738753,3,0,2),(1837715,3,1,2),(1674873,4,0,2),(308684,5,0,2)]
def tabH:Tab:=[
 (115098843,0,0,0),(9275582,0,1,0),(-23415517,0,2,0),(16893417,0,3,0),
 (12043407,0,4,0),(-23741071,1,0,0),(13842160,1,1,0),(-23406587,1,2,0),
 (-17080073,1,3,0),(108162965,2,0,0),(5840250,2,1,0),(-5437149,2,2,0),
 (14413045,3,0,0),(9252712,3,1,0),(-5837840,4,0,0),(25280142,5,0,0),
 (12986163,0,0,1),(9882410,0,1,1),(-6499046,0,2,1),(-19760693,0,3,1),
 (-9680069,0,4,1),(-366639,1,0,1),(-51766379,1,1,1),(-26124853,1,2,1),
 (-14473371,1,3,1),(4633884,2,0,1),(22881846,2,1,1),(4329361,2,2,1),
 (60034330,3,0,1),(11438951,3,1,1),(-3732407,4,0,1),(20411153,5,0,1),
 (23582583,0,0,2),(9905159,0,1,2),(-3023485,0,2,2),(2402924,0,3,2),
 (2145212,0,4,2),(-3353739,1,0,2),(20601034,1,1,2),(49427192,1,2,2),
 (28800996,1,3,2),(-24735850,2,0,2),(-32710427,2,1,2),(-16530382,2,2,2),
 (27723371,3,0,2),(12350627,3,1,2),(2636927,4,0,2),(5203107,5,0,2)]
def tabG:Tab:=[
 (139850427,0,0,0),(-23458848,0,1,0),(-747772,0,2,0),(26337973,0,3,0),
 (5047879,0,4,0),(-12245736,1,0,0),(4027798,1,1,0),(-33502819,1,2,0),
 (-20886588,1,3,0),(29390762,2,0,0),(-34518221,2,1,0),(16243086,2,2,0),
 (17048967,3,0,0),(-12363941,3,1,0),(-21508363,4,0,0),(-2177101,5,0,0),
 (29873084,0,0,1),(-1589226,0,1,1),(2471532,0,2,1),(-1223821,0,3,1),
 (-15614451,0,4,1),(-18123225,1,0,1),(-11316330,1,1,1),(8066072,1,2,1),
 (-33170734,1,3,1),(-24229299,2,0,1),(-76169896,2,1,1),(-60150218,2,2,1),
 (16174556,3,0,1),(-14551644,3,1,1),(-10884297,4,0,1),(7194573,5,0,1),
 (22391235,0,0,2),(4055932,0,1,2),(-13561557,0,2,2),(4385623,0,3,2),
 (16011464,0,4,2),(-2624918,1,0,2),(-11202047,1,1,2),(50217783,1,2,2),
 (52392039,1,3,2),(-22912085,2,0,2),(4478898,2,1,2),(1607629,2,2,2),
 (16696144,3,0,2),(7913232,3,1,2),(-6576471,4,0,2),(7049686,5,0,2)]
def tabC:Tab:=[
 (130437492,0,0,0),(15850046,0,1,0),(-11095812,0,2,0),(16017140,0,3,0),
 (6900380,0,4,0),(-5789090,1,0,0),(20133955,1,1,0),(-4699122,1,2,0),
 (-12126379,1,3,0),(38528059,2,0,0),(-4110531,2,1,0),(3002960,2,2,0),
 (36732341,3,0,0),(12236959,3,1,0),(-15240748,4,0,0),(-1349348,5,0,0),
 (17240109,0,0,1),(-4871456,0,1,1),(-10171173,0,2,1),(-4911516,0,3,1),
 (-3333740,0,4,1),(-7861277,1,0,1),(-16792973,1,1,1),(3508755,1,2,1),
 (-8153881,1,3,1),(-9695344,2,0,1),(-6045807,2,1,1),(-2496901,2,2,1),
 (45491785,3,0,1),(13050282,3,1,1),(-7709149,4,0,1),(-3900023,5,0,1),
 (18102901,0,0,2),(13426973,0,1,2),(5495227,0,2,2),(1416192,0,3,2),
 (866249,0,4,2),(-729533,1,0,2),(10430539,1,1,2),(35114417,1,2,2),
 (19198392,1,3,2),(-14930290,2,0,2),(-19432044,2,1,2),(-18955173,2,2,2),
 (12362228,3,0,2),(1785176,3,1,2),(-2164324,4,0,2),(-1547208,5,0,2)]
def tabD:Tab:=[
 (5087324,0,0,0),(-3844674,0,1,0),(-8504429,0,2,0),(1730773,0,3,0),
 (8711926,0,4,0),(-9665867,1,0,0),(-417454,1,1,0),(8688720,1,2,0),
 (5514857,1,3,0),(2371950,2,0,0),(3283091,2,1,0),(5593278,2,2,0),
 (5918970,3,0,0),(819297,3,1,0),(-5175094,4,0,0),(187484,5,0,0),
 (585129,0,0,1),(-3068490,0,1,1),(3632159,0,2,1),(1316511,0,3,1),
 (-2804857,0,4,1),(-5764620,1,0,1),(9370574,1,1,1),(415529,1,2,1),
 (-3565359,1,3,1),(12751576,2,0,1),(-4961602,2,1,1),(-9140816,2,2,1),
 (-2813120,3,0,1),(-5646067,3,1,1),(-13264454,4,0,1),(7249939,5,0,1),
 (-2416594,0,0,2),(1175572,0,1,2),(5745289,0,2,2),(-989755,0,3,2),
 (-5886608,0,4,2),(-536021,1,0,2),(8549672,1,1,2),(-988104,1,2,2),
 (-8988994,1,3,2),(8083848,2,0,2),(-10037728,2,1,2),(-7690805,2,2,2),
 (-1280127,3,0,2),(708727,3,1,2),(-8252744,4,0,2),(6820387,5,0,2)]
def tabP:Tab:=[
 (-28462119,0,0,0),(19701683,1,0,0),(-9377805,2,0,0),(9075946,3,0,0),
 (15565,4,0,0),(863956,5,0,0),(-3889760,6,0,0),(-1491509,7,0,0),
 (1790464,8,0,0),(572790,9,0,0),(-7103552,0,0,1),(4535990,1,0,1),
 (545919,2,0,1),(1349346,3,0,1),(789585,4,0,1),(-7313007,5,0,1),
 (2098482,6,0,1),(5011633,7,0,1),(-297501,8,0,1),(-1787851,9,0,1),
 (290958,0,0,2),(-547221,1,0,2),(-502114,2,0,2),(131402,3,0,2),
 (-2664733,4,0,2),(-5212651,5,0,2),(5293286,6,0,2),(6416710,7,0,2),
 (-1891888,8,0,2),(-2960964,9,0,2)]
def tabK:Tab:=[
 (13274826,0,0,0),(-5465332,1,0,0),(3452369,2,0,0),(-2469381,0,0,1),
 (3644371,1,0,1),(-716070,2,0,1),(1582005,0,0,2),(-37687,1,0,2),
 (-775047,2,0,2)]
def tabN:Tab:=[
 (2612239,0,3,0),(11623838,1,2,0),(-58345405,2,1,0),(6235289,3,0,0),
 (-286334030,0,3,1),(2032499760,1,2,1),(19010054727,2,1,1),(16586745868,3,0,1),
 (6236669604,0,3,2),(6335225000,1,2,2),(-23836275455,2,1,2),(-44351938017,3,0,2)]
def tabQ:Tab:=[
 (2761100,0,3,0),(-248871364,1,2,0),(3882510331,2,1,0),(32819167919,3,0,0),
 (-288624000,0,3,1),(8802418182,1,2,1),(15234449036,2,1,1),(-108310731280,3,0,1),
 (6245888889,0,3,2),(-6286909091,1,2,2),(-30800367309,2,1,2),(80232907588,3,0,2)]

def pol (m x v:ℝ):Tab→ ℝ
 | []=>0
 | (c,i,j,k)::l=>(c:ℝ)/100000000*m^i*x^j*v^k+pol m x v l
def parts (m x v:PP):Tab→ PP × PP × PP
 | []=>(0,0,0)
 | (c,i,j,k)::l=>
   let a:=PP.rat c 100000000*m^i*x^j
   let b:=parts m x v l
   match k with
   | 0=>(a+b.1,b.2)
   | 1=>(b.1,a+b.2.1,b.2.2)
   | n+2=>(b.1,b.2.1,a*v^n+b.2.2)
def tableP (m x v:PP) (l:Tab):PP:=
 let b:=parts m x v l
 b.1+v*(b.2.1+v*b.2.2)
variable {a b c d:ℝ}
lemma er (i:ℤ) (j:ℕ) (h:0 < j):(PP.rat i j h).atR a b c d=(i:ℝ)/j:=rfl
lemma calc_eval (m x v:PP) (l:Tab):(tableP m x v l).atR a b c d =
   pol (m.atR a b c d) (x.atR a b c d) (v.atR a b c d) l:=by
 induction l with
 | nil=>simp only [tableP,parts,pol,ea,em,en 0,Nat.cast_zero,mul_zero,add_zero]
 | cons h l ih=>
   rcases h with ⟨z,i,j,k⟩
   rw [pol,← ih]
   rcases k with _|(_|k)
   all_goals
     simp only [tableP,parts,ea,em,ep,er]
     (clear * -;grobner -abstractProof)
def sig (v:ℝ):=174/1000+80/1000*v
def price (v m:ℝ):=(1-m^2)*(1+m*pol m 1 v tabP)
def kap (v m:ℝ):=m*pol m 1 v tabK
def sigP (v:PP):=PP.rat 174 1000+PP.rat 80 1000*v
def priceP (v m:PP):=(1-m^2)*(1+m*tableP m 1 v tabP)
def kapP (v m:PP):=m*tableP m 1 v tabK
lemma eA:PP.A.atR a b c d=a:=rfl
lemma eB:PP.B.atR a b c d=b:=rfl
lemma eC:PP.C.atR a b c d=c:=rfl
lemma eD:PP.D.atR a b c d=d:=rfl
lemma esig (v:PP):(sigP v).atR a b c d=sig (v.atR a b c d):=by
 simp only [sigP,sig,ea,em,er];norm_num
lemma ek (v m:PP):(kapP v m).atR a b c d=kap (v.atR a b c d) (m.atR a b c d):=by
 simp only [kapP,kap,em,calc_eval,en 1,Nat.cast_one]
lemma eprice (v m:PP):(priceP v m).atR a b c d=price (v.atR a b c d) (m.atR a b c d):=by
 simp only [priceP,price,ea,es,em,ep,calc_eval,en 1,Nat.cast_one]
end HalfOrder.OrderStep.Middle
namespace HalfOrder.OrderStep.Middle
open Packed.Four Set
def vv:PP:=2*PP.C-1
def st:PP:=sigP vv
def ps:PP:=st*(1+st*PP.rat 1 2)
def hneg:PP:=PP.rat (-1) 2
def hpos:PP:=PP.rat 1 2
def andP:PP :=
 let Z:=ps^2
 2*ps+st*kapP vv hneg*(6*Z-9*Z^2)-2*st*priceP vv hneg
def orP:PP :=
 let Z:=ps^2
 let L:=1-Z*PP.rat 1 2-PP.rat 14 100*Z^2
 let T:=3+2*st*priceP vv hpos-st*kapP vv hpos*(6*Z-3*Z^2)-2*L
 4*Z*(2+Z)-(T^2-1-2*Z)^2
def rootP:PP :=
 let y:=PP.D
 let N:=tableP y 1 st tabN
 let Q:=tableP y 1 st tabQ
 let J:=(1+y)*Q+st*PP.rat 1 2*(1-y)^2*N
 st*(1+st*PP.rat 1 2)^2*(1+y)^2*Q^4-N*J*(2*y*Q^2+st*(1-y)^2*N*J)
def Good (f:PP):=Cover f.check Cell.root
def Init:Prop:=Good andP∧Good orP∧Good (tableP PP.D 1 st tabN) ∧
 Good (tableP PP.D 1 st tabQ-PP.rat 1 100000000)∧Good rootP
def angleP (v m x u:PP) :=
 let s:=sigP v
 let y:=s*(1-u)
 let E:=y+u
 let q:=E^2-y^2
 let N:=tableP y E s tabN
 let Q:=tableP y E s tabQ
 let f:=tableP m (4*x-1) v
 let V:=f tabV
 let H:=f tabH
 let G:=f tabG
 let C:=f tabC
 let D:=f tabD
 let k:=kapP v m
 let L:=V*k-(V-x^2*H-s*x*G)*kapP v (m-x)
 let R:=V*k-(V+s*x*G)*kapP v (m+x)
 let Z:=(s*(1+s*PP.rat 1 2))^2
 ((V*s*N*(E-y)^2+Q*(x^2*H*y*E-s*x*G*(E-y)*E))*E^4,
 Q*((s*x*(G-C)*q+s*x^2*D*E^2-x^2*H*y^2+s*(L*y^2+R*E^2))*E^4),
 Q*s*(3*V*k*Z*q^2*(E^2+y^2)-L*y^6-R*E^6))
def fx (j:ℕ) (q r:ℝ) :=
 if j=1 then q*r/4 else if j=0 then q/4 else (q+1)/4
def fm (j:ℕ) (c x:ℝ) :=
 if j=2 then (2*c-1)*(3/2-3*x) else (2*c-1)*(1-x)
def fu (j:ℕ) (q r:ℝ):=if j=0 then q*r else r
def xp (j:ℕ):=(if j=1 then PP.B*PP.D else if j=0 then PP.B else PP.B+1)*PP.rat 1 4
def mp (j:ℕ) :=
 (2*PP.A-1)*(if j=2 then PP.rat 3 2-3*xp j else 1-xp j)
def up (j:ℕ):=if j=0 then PP.B*PP.D else PP.D
def angleCheck (j:ℕ):=triCheck j (angleP vv (mp j) (xp j) (up j))
def guards (j:ℕ) :=
 let x:=xp j
 let m:=mp j
 let f:=tableP m (4*x-1) vv
 let V:=f tabV
 let G:=f tabG
 let A:=V-x^2*f tabH-st*x*G
 let B:=V+st*x*G
 (V-PP.rat 1 10,A,B,A*priceP vv (m-x)+B*priceP vv (m+x)+
   x^2*(2*f tabC-(1+m+x)*f tabD)-2*V*priceP vv m)
def Stable (j:ℕ):Prop :=
 let p:=guards j
 Good p.1∧Good p.2.1∧Good p.2.2.1∧Good p.2.2.2
def Test:Prop:=Init∧(∀ j:ℕ,j=0∨j=2→ Stable j) ∧
 ∀ j:ℕ, j≤2→ Cover (angleCheck j) Cell.root
end HalfOrder.OrderStep.Middle
namespace HalfOrder.OrderStep.Middle
open Packed.Four
private abbrev atK {f:ℕ→ Cell→ Bool} {c:Cell} (k:ℕ)
   (h:f k c= true:=by decide +kernel):Cover f c:=Cover.leaf h
private abbrev both {f:ℕ→ Cell→ Bool} {c:Cell} (i:ℕ)
   (h:Cover f (c.cut Seg.left i)) (g:Cover f (c.cut Seg.right i)) :
   Cover f c:=Cover.both i h g
set_option maxHeartbeats 5000000 in
abbrev base0t0:Cover andP.check Cell.root:=(atK 138)
set_option maxHeartbeats 5000000 in
abbrev base0t2:Cover orP.check Cell.root:=(atK 550)
set_option maxHeartbeats 5000000 in
abbrev root0t0:Cover (tableP PP.D 1 st tabN).check Cell.root:=(atK 60)
set_option maxHeartbeats 5000000 in
abbrev root0t1:Cover (tableP PP.D 1 st tabQ-PP.rat 1 100000000).check Cell.root:=(atK 61)
set_option maxHeartbeats 5000000 in
abbrev root0t2:Cover rootP.check Cell.root:=(both 3 (both 3 (both 3 (both 3 (atK 334) (atK 336)) (atK 322)) (atK 311)) (atK 304))
set_option maxHeartbeats 5000000 in
abbrev rec0t0:Cover (guards 0).1.check Cell.root:=(atK 57)
set_option maxHeartbeats 5000000 in
abbrev rec0t1:Cover (guards 0).2.1.check Cell.root:=(atK 72)
set_option maxHeartbeats 5000000 in
abbrev rec0t2:Cover (guards 0).2.2.1.check Cell.root:=(atK 71)
set_option maxHeartbeats 5000000 in
abbrev rec0t3:Cover (guards 0).2.2.2.check Cell.root:=(both 0 (both 2 (both 1 (both 0 (both 1 (both 2 (atK 232) (atK 233)) (atK 229)) (atK 216)) (atK 199)) (both 0 (both 1 (atK 212) (atK 216)) (atK 201))) (both 0 (atK 200) (both 2 (atK 208) (atK 210))))
set_option maxHeartbeats 5000000 in
abbrev rec2t0:Cover (guards 2).1.check Cell.root:=(atK 61)
set_option maxHeartbeats 5000000 in
abbrev rec2t1:Cover (guards 2).2.1.check Cell.root:=(atK 78)
set_option maxHeartbeats 5000000 in
abbrev rec2t2:Cover (guards 2).2.2.1.check Cell.root:=(atK 76)
set_option maxHeartbeats 5000000 in
abbrev rec2t3:Cover (guards 2).2.2.2.check Cell.root:=(both 0 (atK 194) (both 1 (atK 220) (atK 224)))
lemma initDone:Init:=⟨base0t0,base0t2,root0t0,root0t1,root0t2⟩
lemma rec0Done:Stable 0:=⟨rec0t0,rec0t1,rec0t2,rec0t3⟩
lemma rec2Done:Stable 2:=⟨rec2t0,rec2t1,rec2t2,rec2t3⟩
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
abbrev ang0:Cover (angleCheck 0) Cell.root :=
(both 3 (both 3 (both 0 (both 3 (both 0 (both 3 (atK 8397198) (atK 8597283215)) (both 3 (both 3 (atK 8397208) (atK 8397209)) (atK 36061811384025505))) (both 0 (atK 23079840898184401298) (both 3 (atK 27693780917597266335) (both 1 (both 0 (atK 22534504781468084) (atK 36054106204307899)) (atK 8596234661))))) (both 3 (both 3 (both 0 (both 3 (atK 8397209) (atK 8597283226)) (both 3 (both 3 (atK 8397220) (both 0 (atK 8397227) (atK 8397228))) (atK 8597283227))) (atK 13204885352848)) (both 0 (both 3 (atK 18461392876798493084) (atK 9013801697419668)) (atK 13847451757872951696)))) (both 0 (both 3 (both 0 (both 3 (both 1 (atK 28358431659620662534574) (atK 8597283237)) (atK 37811241837895159415204)) (both 3 (both 0 (both 3 (both 1 (atK 9013801697419698) (atK 8596234679)) (atK 22534504781468080)) (atK 9013801697419675)) (atK 9013801697419668))) (both 0 (atK 17606155190675) (both 1 (atK 8595186073) (atK 8596234656)))) (both 0 (atK 8802539676036) (both 3 (atK 18029801343304086) (atK 8594137487))))) (both 0 (both 0 (both 1 (both 1 (atK 8597283222) (atK 8597283227)) (atK 8397200)) (atK 8397181)) (atK 8397175)))
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
abbrev ang1:Cover (angleCheck 1) Cell.root :=
(atK 8397159)
set_option maxHeartbeats 180000000 in
set_option maxRecDepth 8000 in
abbrev ang2:Cover (angleCheck 2) Cell.root :=
(both 3 (both 3 (both 0 (atK 12895400314) (atK 13205960143230)) (both 1 (atK 1153984241746164294073) (both 3 (atK 27045809589608851) (atK 55392073141077459357)))) (atK 8803615514992))

lemma allMid:Test:=by
 refine ⟨initDone,?_,?_⟩
 · intro j hj
   rcases hj with rfl|rfl
   · exact rec0Done
   exact rec2Done
 intro j hj
 interval_cases j
 · exact ang0
 · exact ang1
 exact ang2
end HalfOrder.OrderStep.Middle
namespace HalfOrder
lemma mix6 {p y:ℝ} (hp:0≤ p) (hp':p≤1)
   :
   let a:=mix p y 1
   let b:=mix p 1 y
   let z:=p*(1-p)
   a^2+b^2=y^2+1∧a^6+b^6=y^6+1-3*z*(1-y^2)^2*(1+y^2):=by
 intro a b z
 have h:0≤1-p:=sub_nonneg.mpr hp'
 have h₁:a^2=(1-p)*y^2+p*1^2:=Real.sq_sqrt (by positivity)
 have h₂:b^2=p*y^2+(1-p)*1^2:=by rw [add_comm];exact Real.sq_sqrt (by positivity)
 unfold z
 refine ⟨by linarith («discharger»:=by clear * -;grobner -abstractProof) only [h₁,h₂],?_⟩
 rw [show a^6=(a^2)^3 by (clear * -;grobner -abstractProof),show b^6=(b^2)^3 by (clear * -;grobner -abstractProof),h₁,h₂]
 grobner -abstractProof
lemma mix_scale (p y:ℝ) {t:ℝ} (ht:0≤ t):
   mix p (y*t) t= mix p y 1*t∧mix p t (y*t)= mix p 1 y*t:=by
 have h (a b:ℝ):mix p (a*t) (b*t)=mix p a b*t:=by
   unfold mix
   rw [mul_pow,mul_pow,← mul_assoc (1-p),
     ←mul_assoc p,← add_mul,Real.sqrt_mul' _ (sq_nonneg t),Real.sqrt_sq ht]
 simpa only [one_mul] using And.intro (h y 1) (h 1 y)
end HalfOrder
namespace HalfOrder
namespace Packed.Four
def ipow (x:ℤ) (n:ℕ):ℤ:=
 if 0≤ x∨n%2=0 then ((x.natAbs^n:ℕ):ℤ) else -((x.natAbs^n:ℕ):ℤ)
lemma ipow_eq (x:ℤ) (n:ℕ):ipow x n=x^n:=by
 unfold ipow
 rcases le_or_gt 0 x with h|h
 · rw [if_pos (Or.inl h)]
   push_cast
   rw [abs_of_nonneg h]
 · have ha:(|x|:ℤ)=-x:=abs_of_neg h
   split_ifs with h1
   · have he:n%2=0:=by omega
     push_cast
     rw [ha,neg_pow,Even.neg_one_pow (Nat.even_iff.mpr he),one_mul]
   · have ho:n%2=1:=by omega
     push_cast
     rw [ha,neg_pow,Odd.neg_one_pow (Nat.odd_iff.mpr ho)]
     (clear * -;grobner -abstractProof)
end Packed.Four
namespace Packed.Four
def Cap (f:Term) (i j:ℕ):=f.shape.le ⟨i,i,j,0⟩
lemma Cap.mul {f g:Term} {i j a b:ℕ} (h:Cap f i j) (l:Cap g a b):Cap (f*g) (i+a) (j+b):=by
 change (f.shape.add g.shape).le _
 simp only [Cap,Box.le,Box.add] at *; omega
lemma Cap.pow {f:Term} {i j:ℕ} (h:Cap f i j) (m:ℕ):Cap (f^m) (i*m) (j*m):=by
 simp only [Cap,Box.le] at *
 rw [mul_comm i,mul_comm j]
 refine ⟨Nat.mul_le_mul_left m h.1,Nat.mul_le_mul_left m h.2.1,
   Nat.mul_le_mul_left m h.2.2.1,?_⟩
 change m*f.shape.r≤0
 rw [Nat.eq_zero_of_le_zero h.2.2.2,mul_zero]
lemma Cap.join {f g:Term} {i j:ℕ} (h:Cap f i j) (l:Cap g i j):(f.shape.join g.shape).le ⟨i,i,j,0⟩:=by
 simp only [Cap,Box.le,Box.join] at *;omega
structure Fr where
 n:Term
 d:ℕ
 i:ℕ
 j:ℕ
 hd:0 < d:=by decide
 hn:Cap n i j
 v:ℕ→ ℕ→ ℕ→ ℕ→ ℤ
 hv:∀ k A B C,v k A B C=n.fast k A B C
 bd:ℕ
 hb:bd=n.bound
namespace Fr
def leaf (n:Term) (d i j:ℕ) (hd:0<d) (hn:Cap n i j):Fr:=⟨n,d,i,j,hd,hn,fun k A B C=>n.fast k A B C,fun _ _ _ _=>rfl,n.bound,rfl⟩
def pad (a:Term) (k:ℕ) (b:Term):=if k=0 then a else a*b^k
def up (a:Fr) (d i j:ℕ) :=
 let q:=d/a.d
 pad (pad (if q=1 then a.n else a.n*Term.num q) (i-a.i) (1+Term.X+Term.Y)) (j-a.j) (1+Term.Z)
lemma upCap (a:Fr) (d:ℕ) {i j:ℕ} (h:a.i≤ i) (l:a.j≤ j):Cap (a.up d i j) i j:=by
 have padCap {p q:Term} {m n r u:ℕ} (hp:Cap p m n) (hq:Cap q r u) (k:ℕ) :
     Cap (pad p k q) (m+r*k) (n+u*k):=by
   unfold pad;split
   · subst k;simpa using hp
   exact hp.mul (hq.pow k)
 have s:Cap (if d/a.d=1 then a.n else a.n*Term.num (d/a.d)) a.i a.j:=by
   split
   · exact a.hn
   exact a.hn.mul (show Cap (Term.num (d/a.d)) 0 0 from ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩)
 have t:=padCap (padCap s (show Cap (1+Term.X+Term.Y) 1 0 by unfold Cap Box.le;decide) (i-a.i))
   (show Cap (1+Term.Z) 0 1 by unfold Cap Box.le;decide) (j-a.j)
 unfold up
 simpa only [Nat.one_mul,Nat.zero_mul,Nat.add_zero,Nat.add_sub_of_le h,Nat.add_sub_of_le l] using t
lemma fly_mul (f g:Term) (k A B C:ℕ):(f*g).fast k A B C=f.fast k A B C*g.fast k A B C:=rfl
lemma fly_pad (t w:Term) (m k A B C:ℕ):(pad t m w).fast k A B C=t.fast k A B C*(w.fast k A B C)^m:=by
 unfold pad;split
 · subst m;simp
 · rfl
lemma bound_pad (t w:Term) (m:ℕ):(pad t m w).bound=t.bound*w.bound^m:=by
 unfold pad;split
 · subst m;simp
 · rfl
def upV (a:Fr) (d i j k A B C:ℕ):ℤ:=
 Int.mul (a.v k A B C) (Int.ofNat (Nat.mul (Nat.div d a.d)
   (Nat.mul (Nat.pow (1+(1 <<< (k+1))+(1 <<< ((k+1)*A))) (Nat.sub i a.i))
     (Nat.pow (1+(1 <<< ((k+1)*(A*B)))) (Nat.sub j a.j)))))
def upB (a:Fr) (d i j:ℕ):ℕ:=
 Nat.mul (Nat.mul a.bd (Nat.div d a.d)) (Nat.mul (Nat.pow 3 (Nat.sub i a.i)) (Nat.pow 2 (Nat.sub j a.j)))
lemma up_fly (a:Fr) (d i j k A B C:ℕ):(a.up d i j).fast k A B C=upV a d i j k A B C:=by
 have e:(if d/a.d=1 then a.n else a.n*Term.num (d/a.d)).fast k A B C=a.v k A B C*((d/a.d:ℕ):ℤ):=by
   rw [a.hv];split
   · rename_i h;rw [h];simp
   · rw [fly_mul];rfl
 have w1:(1+Term.X+Term.Y).fast k A B C=1+((radix k:ℕ):ℤ)+((1 <<< ((k+1)*A):ℕ):ℤ):=rfl
 have w2:(1+Term.Z).fast k A B C=1+((1 <<< ((k+1)*(A*B)):ℕ):ℤ):=rfl
 have u:upV a d i j k A B C=a.v k A B C*((d/a.d*((1+(1 <<< (k+1))+(1 <<< ((k+1)*A)))^(i-a.i)*
     (1+(1 <<< ((k+1)*(A*B))))^(j-a.j)):ℕ):ℤ):=rfl
 unfold up
 rw [fly_pad,fly_pad,e,w1,w2,u]
 simp only [radix,Nat.shiftLeft_eq,one_mul]
 push_cast;(clear * -;grobner -abstractProof)
lemma up_bound (a:Fr) (d i j:ℕ):(a.up d i j).bound=upB a d i j:=by
 have e:(if d/a.d=1 then a.n else a.n*Term.num (d/a.d)).bound=a.bd*(d/a.d):=by
   rw [a.hb];split
   · rename_i h;rw [h];simp
   · rfl
 have u:upB a d i j=a.bd*(d/a.d)*(3^(i-a.i)*2^(j-a.j)):=rfl
 unfold up
 rw [bound_pad,bound_pad,e,u]
 have w1:(1+Term.X+Term.Y).bound=3:=rfl
 have w2:(1+Term.Z).bound=2:=rfl
 rw [w1,w2];(clear * -;grobner -abstractProof)
def binA (a b:Fr):Fr :=
 let d:=Nat.lcm a.d b.d
 let i:=Nat.add a.i (Nat.sub b.i a.i)
 let j:=Nat.add a.j (Nat.sub b.j a.j)
 ⟨a.up d i j+b.up d i j,d,i,j,Nat.lcm_pos a.hd b.hd,by
   unfold Cap;exact Cap.join (upCap a d (Nat.le_add_right _ _) (Nat.le_add_right _ _))
     (upCap b d (show b.i≤ a.i+(b.i-a.i) by omega) (show b.j≤ a.j+(b.j-a.j) by omega)),
  fun k A B C=>Int.add (upV a d i j k A B C) (upV b d i j k A B C),
  fun k A B C=>by rw [← up_fly,← up_fly];rfl,
  Nat.add (upB a d i j) (upB b d i j),by rw [← up_bound,← up_bound];rfl⟩
def binS (a b:Fr):Fr :=
 let d:=Nat.lcm a.d b.d
 let i:=Nat.add a.i (Nat.sub b.i a.i)
 let j:=Nat.add a.j (Nat.sub b.j a.j)
 ⟨a.up d i j-b.up d i j,d,i,j,Nat.lcm_pos a.hd b.hd,by
   unfold Cap;exact Cap.join (upCap a d (Nat.le_add_right _ _) (Nat.le_add_right _ _))
     (upCap b d (show b.i≤ a.i+(b.i-a.i) by omega) (show b.j≤ a.j+(b.j-a.j) by omega)),
  fun k A B C=>Int.sub (upV a d i j k A B C) (upV b d i j k A B C),
  fun k A B C=>by rw [← up_fly,← up_fly];rfl,
  Nat.add (upB a d i j) (upB b d i j),by rw [← up_bound,← up_bound];rfl⟩
def mulF (a b:Fr):Fr:=⟨a.n*b.n,Nat.mul a.d b.d,Nat.add a.i b.i,Nat.add a.j b.j,Nat.mul_pos a.hd b.hd,a.hn.mul b.hn,
 fun k A B C=>Int.mul (a.v k A B C) (b.v k A B C),fun k A B C=>by rw [fly_mul,← a.hv,← b.hv];rfl,
 Nat.mul a.bd b.bd,by rw [a.hb,b.hb];rfl⟩
def powF (a:Fr) (m:ℕ):Fr:=⟨a.n^m,Nat.pow a.d m,Nat.mul a.i m,Nat.mul a.j m,pow_pos a.hd _,a.hn.pow m,
 fun k A B C=>ipow (a.v k A B C) m,fun k A B C=>by rw [a.hv,ipow_eq];rfl,
 Nat.pow a.bd m,by rw [a.hb];rfl⟩
instance:Add Fr:=⟨binA⟩
instance:Sub Fr:=⟨binS⟩
instance:Mul Fr:=⟨mulF⟩
instance:Pow Fr ℕ:=⟨powF⟩
instance (m:ℕ):OfNat Fr m:=⟨⟨.num m,1,0,0,by decide,by change 0≤0∧0≤0∧0≤0∧0≤0;decide,fun _ _ _ _=>Int.ofNat m,fun _ _ _ _=>rfl,m,rfl⟩⟩
def rat (k:ℤ) (d:ℕ) (h:0 < d:=by decide):Fr:=⟨ti k,d,0,0,h,by change 0≤0∧0≤0∧0≤0∧0≤0;decide,
 fun _ _ _ _=>k,fun _ _ _ _=>by show k=((k.toNat:ℕ):ℤ)-(((-k).toNat:ℕ):ℤ);omega,
 Int.natAbs k,by show Int.natAbs k=k.toNat+(-k).toNat;omega⟩

structure At where
 x:ℝ
 y:ℝ
 z:ℝ
 hx:0≤ x
 hy:0≤ y
 hz:0≤ z
variable {p:At}
def den (p:At) (d i j:ℕ):=(d:ℝ)*(1+p.x+p.y)^i*(1+p.z)^j
def ev (p:At) (a:Fr):=a.n.ev p.x p.y p.z 0/den p a.d a.i a.j
lemma dpos {d i j:ℕ} (h:0 < d):0 < den p d i j:=by
 have hx:=p.hx
 have hy:=p.hy
 have hz:=p.hz
 unfold den; positivity
lemma pad_ev (a b:Term) (k:ℕ):
   (pad a k b).ev p.x p.y p.z 0=a.ev p.x p.y p.z 0*(b.ev p.x p.y p.z 0)^k:=by
 unfold pad;split
 · simp_all
 rfl
lemma up_ev {a:Fr} {d i j:ℕ}
   (hd:a.d ∣ d) (hi:a.i≤ i) (hj:a.j≤ j):
   (a.up d i j).ev p.x p.y p.z 0=ev p a*den p d i j:=by
 let q:=d/a.d
 have hq:(q:ℝ)*a.d=d:=by exact_mod_cast Nat.div_mul_cancel hd
 have e:(if q=1 then a.n else a.n*Term.num q).ev p.x p.y p.z 0=a.n.ev p.x p.y p.z 0*q:=by
   split
   · simp_all
   rfl
 unfold up
 rw [pad_ev,pad_ev,e]
 have h0:=dpos (p:=p) (i:=a.i) (j:=a.j) a.hd
 unfold ev;field_simp
 change a.n.ev _ _ _ _ * (q:ℝ)*((↑(1:ℕ):ℝ)+p.x+p.y)^(i-a.i) *
   ((↑(1:ℕ):ℝ)+p.z)^(j-a.j) * _= _
 simp only [den,Nat.cast_one]
 rw [← hq,show i=i-a.i+a.i by omega,show j=j-a.j+a.j by omega]
 simp only [Nat.add_sub_cancel,pow_add]; (clear * -;grobner -abstractProof)
lemma add_ev (a b:Fr):ev p (a+b)=ev p a+ev p b:=by
 have h:=dpos (p:=p) (i:=a.i+(b.i-a.i)) (j:=a.j+(b.j-a.j)) (Nat.lcm_pos a.hd b.hd)
 change ((a.up (Nat.lcm a.d b.d) (a.i+(b.i-a.i)) (a.j+(b.j-a.j))).ev p.x p.y p.z 0+(b.up (Nat.lcm a.d b.d) (a.i+(b.i-a.i)) (a.j+(b.j-a.j))).ev p.x p.y p.z 0)/den p (Nat.lcm a.d b.d) (a.i+(b.i-a.i)) (a.j+(b.j-a.j))= _
 rw [up_ev (Nat.dvd_lcm_left _ _) (Nat.le_add_right _ _) (Nat.le_add_right _ _),
   up_ev (Nat.dvd_lcm_right _ _) (by omega) (by omega)]
 exact (div_eq_iff h.ne').mpr (add_mul ..).symm
lemma sub_ev (a b:Fr):ev p (a-b)=ev p a-ev p b:=by
 have h:=dpos (p:=p) (i:=a.i+(b.i-a.i)) (j:=a.j+(b.j-a.j)) (Nat.lcm_pos a.hd b.hd)
 change ((a.up (Nat.lcm a.d b.d) (a.i+(b.i-a.i)) (a.j+(b.j-a.j))).ev p.x p.y p.z 0-(b.up (Nat.lcm a.d b.d) (a.i+(b.i-a.i)) (a.j+(b.j-a.j))).ev p.x p.y p.z 0)/den p (Nat.lcm a.d b.d) (a.i+(b.i-a.i)) (a.j+(b.j-a.j))= _
 rw [up_ev (Nat.dvd_lcm_left _ _) (Nat.le_add_right _ _) (Nat.le_add_right _ _),
   up_ev (Nat.dvd_lcm_right _ _) (by omega) (by omega)]
 exact (div_eq_iff h.ne').mpr (sub_mul ..).symm
lemma mul_ev (a b:Fr):ev p (a*b)=ev p a*ev p b:=by
 unfold ev
 change (a.n.ev _ _ _ _*b.n.ev _ _ _ _)/den p (a.d*b.d) (a.i+b.i) (a.j+b.j)=_
 rw [div_mul_div_comm]
 congr 1
 simp only [den,Nat.cast_mul,pow_add];(clear * -;grobner -abstractProof)
lemma pow_ev (a:Fr) (m:ℕ):ev p (a^m)=ev p a^m:=by
 unfold ev
 change a.n.ev _ _ _ _ ^m/den p (a.d^m) (a.i*m) (a.j*m)=_
 simp only [div_pow,den,Nat.cast_pow,pow_mul,mul_pow]
lemma num_ev (m:ℕ):ev p (OfNat.ofNat m)=(m:ℝ):=by
 change (m:ℝ)/den p 1 0 0=_
 simp [den]
lemma rat_ev (m:ℤ) (d:ℕ) (h:0 < d):ev p (rat m d h)=(m:ℝ)/d:=by
 simp [ev,rat,den,ev_ti]
end Fr
end Packed.Four
namespace Packed.Four.Fr
def K8 (s m:ℝ):=m*((135-213*s)/1000+m*(-35/100*s+65/1000*m))
def rate (s m:ℝ):=1-s*(27+m*(232+m*(-64+120*m)))/100
def rk (s m:Fr):=m*(rat 135 1000-rat 213 1000*s+m*(rat 65 1000*m-rat 35 100*s))
def rf (s m:Fr):=1-rat 1 100*s*(27+m*(232+m*(120*m-64)))
def rkM (s m:Fr):=rat 39 100*m-rat 7 10*s
def rkL (s m x:Fr):=
 2*(rat 135 1000-rat 213 1000*s-rat 7 10*s*m+rat 65 1000*(3*m^2+x^2))
def rkD (s m x:Fr):=rat 1 2*(rkL s m x+x*rkM s m)
lemma rk_ev (p:At) (s m:Fr):ev p (rk s m)=K8 (ev p s) (ev p m):=by
 simp only [rk,mul_ev,sub_ev,add_ev,rat_ev,K8]
 push_cast;(clear * -;grobner -abstractProof)
lemma rf_ev (p:At) (s m:Fr):ev p (rf s m)=rate (ev p s) (ev p m):=by
 simp only [rf,mul_ev,sub_ev,add_ev,rat_ev,num_ev 1,num_ev 27,num_ev 232,num_ev 120,num_ev 64,rate]
 push_cast;(clear * -;grobner -abstractProof)
lemma K8_zero (s:ℝ):K8 s 0=0:=by simp [K8]
end Packed.Four.Fr
namespace Packed.Four.Fr
def pos (k a b c:ℕ) (f:Fr) :=
 let g:=marks k (a*b*c)
 decide (f.i<a∧f.i<b∧f.j<c∧f.bd<2^k) &&
   ((((g:ℤ)+f.v k a b c).toNat &&& g) == g)
lemma pos_ok {k a b c:ℕ} {f:Fr} (p:At) (h:pos k a b c f=true):0≤ ev p f:=by
 apply div_nonneg _ (dpos f.hd).le
 apply Term.nonneg p.hx p.hy p.hz (le_refl _)
 apply quick_sound
 apply bench_sound
 simp only [pos,f.hb,f.hv,Term.bench,fits,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
 have e:=f.hn
 simp only [Cap,Box.le] at e
 refine ⟨⟨lt_of_le_of_lt e.1 h.1.1,lt_of_le_of_lt e.2.1 h.1.2.1,lt_of_le_of_lt e.2.2.1 h.1.2.2.1,?_,h.1.2.2.2⟩,h.2⟩
 simp only [Box.code,Nat.eq_zero_of_le_zero e.2.2.2,mul_zero,add_zero]
 have sc:f.n.shape.l+1≤ c:=by omega
 have sb:=Nat.mul_le_mul_left b sc
 rw [Nat.mul_succ] at sb
 have sa:=Nat.mul_le_mul_left a (show f.n.shape.j+b*f.n.shape.l+1≤ b*c by omega)
 rw [Nat.mul_succ,←Nat.mul_assoc a b c] at sa
 omega
end Packed.Four.Fr
end HalfOrder
namespace HalfOrder
namespace Packed.Four
structure Ray where
 c:ℤ
 g:ℤ
 e:ℤ
 p:ℤ
 d:ℤ
 l:ℤ
 r:ℤ
 s:ℤ
 a:ℤ
 b:ℤ
 bits:ℕ
end Packed.Four
namespace Packed.Four.Fr
structure Jet where
 c:Fr
 d:Fr
 g:Fr
 e:Fr
 f:Fr
 r:Fr
def wing (s h:Fr) (a b:Ray):=
 let z:=5*s
 let t:=z+7*h
 let q:=(z+2*h)*t
 let u:=fun l:Ray→ ℤ=>rat (l a) 1+s*rat (10*(l b-l a)) 1
 let c:=u Ray.c*q
 let g:=u Ray.g*q
 let v:=fun i j=>z*(u i*t+z*u j)
 Jet.mk c (c-6*g+v Ray.d Ray.l) (g+v Ray.a Ray.b) (u Ray.e*q) (u Ray.p*q) (c+v Ray.r Ray.s)
structure Frame where
 v:Fr
 a:Fr
 b:Fr
 c:Fr
def allPos (ck:Fr→ Bool) (xs:List Fr):=xs.all ck
def freeFrame (x s H V C a b:Fr) :=
 Frame.mk V (V-x*(H*x*C+s*a)) (V+s*x*b) (x*C)
def freeList (m x s H V C a b W:Fr) (j l:Jet) :=
 let i:=C-W
 let J:=j.c
 let d:=i*j.d+W*l.d
 let g:=i*j.g+W*l.g
 let e:=i*j.e+W*l.e
 let f:=i*j.f+W*l.f
 let r:=i*j.r+W*l.r
 let h:=H*x
 let R:=(1+rat 1 2*s)^2
 let D:=rkD s m x
 let M:=rkM s m
 let t:=freeFrame x s H V C a b
 let T:=g-J*D*V
 let F:=rk s m*s*R*H*V*J
 [W,i,V-rat 1 1000000,t.a-rat 1 1000000,t.b-rat 1 1000000,J*a-d,d-J*b,
  s*(J*a-d-6*(T+J*(x*M*V-(h*C+s*a)*rk s (m-x))))+6*h*e,
  d-J*b+6*(T-J*s*b*rk s (m+x)),J*C-6*e,f+4*F,f+rat 199 50*F,
  (2*H*R*V-R*h*(s+h)*C)*J-r]
structure Ticket where
 frame:Frame
 ok:Bool
 next:ℕ
def wideNum (k n i:ℕ):=ti (((n >>> (i*k)) % (2^k):ℕ) - ((2^(k-1):ℕ):ℤ))
def wideFr (n k:ℕ) (w:Bool):Fr :=
 let c:=wideNum k n
 if w then
   (Fr.leaf (c 0+c 3*Term.Y+c 6*Term.X+
     (2*(c 1+c 4*Term.Y+c 7*Term.X)+(c 2+c 5*Term.Y+c 8*Term.X)*Term.Z)*Term.Z) (1) (1) (2) (by decide) (by change 1≤1∧1≤1∧2≤2∧0≤0;decide))
 else
   (Fr.leaf (c 0+c 2*Term.Y+c 4*Term.X+(c 1+c 3*Term.Y+c 5*Term.X)*Term.Z) (1) (1) (1) (by decide) (by change 1≤1∧1≤1∧1≤1∧0≤0;decide))
def fTicket (s m x H V C a b W:Fr) (j l:Jet) (ck:Fr→ Bool) (next:ℕ) :=
 Ticket.mk (freeFrame x s H V C a b)
   (allPos ck ((j.c-s^2) :: (l.c-j.c) :: (j.c-l.c) :: freeList m x s H V C a b W j l)) next
def knotJet (j l:Jet) (a b:Fr) :=
 let f (q:Jet→ Fr):=a*q j+b*q l
 Jet.mk (f Jet.c) (f Jet.d) (f Jet.g) (f Jet.e) (f Jet.f) (f Jet.r)

def shortFrame (s m x H:Fr) (t:Jet) :=
 let D:=rkD s m x
 let V:=t.g-s*t.d*rk s (m+x)
 Frame.mk V (V-x*D*(H*x*t.c+s*t.d)) (V+s*x*D*t.d) (x*D*t.c)

def shortList (s m x H:Fr) (t:Jet) :=
 let T:=shortFrame s m x H t
 let D:=rkD s m x
 let L:=rkL s m x
 let M:=rkM s m
 let W:=(1+rat 1 2*s)^2
 let y:=rk s m*s*W*H*T.v
 [D,t.c,t.c-6*t.e,T.v-s^5,T.a,T.b,
  H*D*t.e-s*(M*T.v+D*(s*t.d*L-H*t.c*rk s (m-x))),
  D*t.f+4*y,D*t.f+rat 199 50*y,
  2*H*W*T.v-D*(t.r+W*(H*x)*(s+H*x)*t.c)]

def miniFr (n k:ℕ) (w:Bool):Fr :=
 let c (i:ℕ):=Term.num ((n >>> (i*k)) % (2^k))
 if w then
   let b (i:ℕ):=c i+(2*c (i+1)+c (i+2)*Term.Z)*Term.Z
   (Fr.leaf (b 0+(b 3+b 6*Term.Y)*Term.Y+(b 9+b 12*Term.Y+b 15*Term.X)*Term.X) (1) (2) (2) (by decide) (by change 2≤2∧2≤2∧2≤2∧0≤0;decide))
 else
   (Fr.leaf (c 0+c 2*Term.Y+c 4*Term.X+(c 1+c 3*Term.Y+c 5*Term.X)*Term.Z) (1) (1) (1) (by decide) (by change 1≤1∧1≤1∧1≤1∧0≤0;decide))
def miniTicket (s m x H a b:Fr) (j l:Jet) (ck:Fr→ Bool) (n:ℕ) :=
 let t:=knotJet j l a b
 Ticket.mk (shortFrame s m x H t) (ck a && ck b && allPos ck (shortList s m x H t)) n
def upZ (a b:ℕ):Fr :=
 (Fr.leaf (0) (1) (a) (b) (by decide) (by change 0≤a∧0≤a∧0≤b∧0≤0;omega))
def site (k a b d:ℕ) (u:Fr) :=
 if d=0 || pos k a a b u then pos k a a b u else pos k a a b (u+upZ (a-1) (b-1))
abbrev Table:=ℕ→ ℕ→ ℕ→ ℤ
def val (w:Table) (i j k:ℕ) (s:ℝ):=
 (w i j k:ℝ)/1000000000*(1-10*s)+(w (i+5) j k:ℝ)/1000000000*(10*s)
def cubic (w:Table) (i j h:ℕ):ℤ:=
 let a:=w i j 0
 let b:=w i (j+1) 0
 let c:=w i j 1
 let d:=w i (j+1) 2
 if h=0 then 8*a else if h=1 then c else if h=2 then 24*(b-a)-2*c-d else 16*(a-b)+c+d
def spline (w:Table) (i j:ℕ) (s q:Fr):=
 let y:=q-rat j 1
 let f (h:ℕ):=
   let a:=cubic w i j h
   rat a 8000000000+s*rat (10*(cubic w (i+5) j h-a)) 8000000000
 f 0+y*(f 1+y*(f 2+y*f 3))
def fee (i:ℕ):=if i=0 then 0 else if i=1 then 2 else if i=2 then 5 else if i=3 then 9 else 13
def rateAt (s m:ℝ) (i:ℕ):=(fee i:ℝ)/50 *rate s m
def fees (s m:Fr) (i:ℕ):=rat (fee i) 50*rf s m
structure Node where
 u:ℕ
 v:ℕ
def dbl (a:Node):=Node.mk (2*a.u) (2*a.v)
def mid (a b:Node):=Node.mk (a.u+b.u) (a.v+b.v)
structure Tile where
 a:Node
 b:Node
 c:Node
 d:ℕ
 q:ℕ
 h:ℕ
def Tile.has (t:Tile) (l r s:ℝ):Prop:=
 0 < t.d∧0 < t.h∧(t.q:ℝ)≤ t.h*s∧(t.h:ℝ)*s < t.q+19∧
 ∃ a b c:ℝ,0 < a∧0≤ b∧0≤ c∧a+b+c=1∧
   a*t.a.u+b*t.b.u+c*t.c.u=t.d*l∧a*t.a.v+b*t.b.v+c*t.c.v=t.d*r
def Tile.swap (t:Tile):={t with b:=t.c,c:=t.b}
def Tile.cut (t:Tile) (w:Bool):Tile:=
 ⟨dbl t.a,mid t.b t.c,dbl (if w then t.b else t.c),2*t.d,t.q,t.h⟩
def Tile.cutA (t:Tile) (w:Bool):Tile:=
 let a:=dbl t.a
 let b:=mid t.a t.b
 ⟨if w then a else b,if w then b else dbl t.b,dbl t.c,2*t.d,t.q,t.h⟩
def Tile.cutS (t:Tile) (w:Bool):=
 {t with h:=2*t.h,q:=if w then 2*t.q else 2*t.q+19}
def Tile.split (t:Tile) (j:ℕ):Bool→ Tile:=
 if j=0 then t.cutS else if j=1 then t.cut else if j=2 then t.cutA else t.swap.cutA
variable {t:Tile} {l r s:ℝ}
lemma Tile.has.cut (h:t.has l r s):(t.cut true).has l r s∨(t.cut false).has l r s:=by
 obtain ⟨hd,he,h1,h2,a,b,c,ha,hb,hc,hs,h₁,h₂⟩:=h
 simp only [Tile.cut,Tile.has,dbl,mid,if_true,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rcases le_total c b with h|h
 · left
   refine ⟨by omega,he,h1,h2,a,2*c,b-c,ha,by positivity,by grind_linarith -abstractProof,by grind_linarith -abstractProof,?_,?_⟩
   · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*h₁
   · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*h₂
 right
 refine ⟨by omega,he,h1,h2,a,2*b,c-b,ha,by positivity,by grind_linarith -abstractProof,by grind_linarith -abstractProof,?_,?_⟩
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*h₁
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*h₂
lemma Tile.has.cutA (h:t.has l r s):(t.cutA true).has l r s∨(t.cutA false).has l r s:=by
 obtain ⟨hd,he,h1,h2,a,b,c,ha,hb,hc,hs,h₁,h₂⟩:=h
 simp only [Tile.cutA,Tile.has,dbl,mid,if_true,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
 rcases lt_or_ge b a with h|h
 · left
   refine ⟨by omega,he,h1,h2,a-b,2*b,c,by grind_linarith -abstractProof,by positivity,hc,by grind_linarith -abstractProof,?_,?_⟩
   · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*h₁
   · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*h₂
 right
 refine ⟨by omega,he,h1,h2,2*a,b-a,c,by positivity,by grind_linarith -abstractProof,hc,by grind_linarith -abstractProof,?_,?_⟩
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*h₁
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*h₂
lemma Tile.has.split (h:t.has l r s) (j:ℕ):
   (t.split j true).has l r s∨(t.split j false).has l r s:=by
 unfold Tile.split
 split
 · obtain ⟨hd,he,h1,h2,hb⟩:=h
   simp only [Tile.cutS,Tile.has,if_true,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
   rcases lt_or_ge (2*t.h*s) (2*t.q+19) with h|h
   · exact .inl ⟨hd,by omega,by grind_linarith -abstractProof,h,hb⟩
   exact .inr ⟨hd,by omega,h,by grind_linarith -abstractProof,hb⟩
 split
 · exact h.cut
 split
 · exact h.cutA
 have H:t.swap.has l r s:=by
   obtain ⟨hd,he,h1,h2,a,b,c,ha,hb,hc,hs,h₁,h₂⟩:=h
   exact ⟨hd,he,h1,h2,a,c,b,ha,hc,hb,by grind_linarith -abstractProof,by dsimp [Tile.swap];grind_linarith -abstractProof,by dsimp [Tile.swap];grind_linarith -abstractProof⟩
 exact H.cutA
def Tile.view (t:Tile) (f:Node→ ℕ):Fr:=
 (Fr.leaf (Term.num (f t.a)+Term.num (f t.b)*Term.X+Term.num (f t.c)*Term.Y) (max 1 t.d) (1) (0) (by omega) (by change 1≤1∧1≤1∧0≤0∧0≤0;decide))
def Tile.noise (t:Tile):Fr:=
 (Fr.leaf (Term.num t.q+Term.num (t.q+19)*Term.Z) (max 1 t.h) (0) (1) (by omega) (by change 0≤0∧0≤0∧1≤1∧0≤0;decide))
lemma Tile.has.rep (h:t.has l r s):
   ∃ p:At,ev p (t.view Node.u)=l∧ev p (t.view Node.v)=r∧ev p t.noise=s:=by
 obtain ⟨hd,he,h1,h2,a,b,c,ha,hb,hc,hs,h₁,h₂⟩:=h
 let Z:=(t.h*s-t.q)/(t.q+19-t.h*s)
 have hZ:=div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2.le)
 let p:At:=⟨b/a,c/a,Z,by positivity,by positivity,hZ⟩
 refine ⟨p,?_,?_,?_⟩
 · change ((t.a.u:ℝ)+t.b.u*(b/a)+t.c.u*(c/a))/den p (max 1 t.d) 1 0=_
   rw [div_eq_iff (dpos (p:=p) (show 0 < max 1 t.d by omega)).ne']
   simp [p,den,max_eq_right (show 1≤ t.d by omega)]
   field_simp; linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₁-t.d*l*hs
 · change ((t.a.v:ℝ)+t.b.v*(b/a)+t.c.v*(c/a))/den p (max 1 t.d) 1 0=_
   rw [div_eq_iff (dpos (p:=p) (show 0 < max 1 t.d by omega)).ne']
   simp [p,den,max_eq_right (show 1≤ t.d by omega)]
   field_simp; linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₂-t.d*r*hs
 change ((t.q:ℝ)+((t.q+19:ℕ):ℝ)*Z)/den p (max 1 t.h) 0 1=_
 have hh:0 < t.q+19-t.h*s:=by grind_linarith -abstractProof
 rw [div_eq_iff (dpos (p:=p) (show 0 < max 1 t.h by omega)).ne']
 simp [den,p,Z,max_eq_right (show 1≤ t.h by omega)]
 field_simp;(clear * -;grobner -abstractProof)
end Packed.Four.Fr
namespace Packed.Four.Fr
def visit (f:Tile→ ℕ→ ℕ):ℕ→ Tile→ ℕ→ ℕ
 | 0,_,_=>0
 | n+1,t,k=>
   if k%8<4 then
     let j:=k%8
     let r:=visit f n (t.split j true) (k/8)
     if r=0 then 0 else visit f n (t.split j false) r
   else f t k
def accept (f:Tile→ ℕ→ ℕ) (t:Tile) (k:ℕ):=visit f 30 t k ==1
lemma visit_ok {f:Tile→ ℕ→ ℕ} {t:Tile} {k:ℕ} {l r s:ℝ}
   {q:Prop} (hh:t.has l r s)
   (hf:∀ (x:Tile) j,x.has l r s→ f x j ≠ 0→ q)
   (h:accept f t k= true):q:=by
 unfold accept at h
 have hp:visit f 30 t k ≠ 0:=by rw [beq_iff_eq.mp h];decide
 clear h
 generalize 30= n at hp
 induction n generalizing t k with
 | zero=>simp [visit] at hp
 | succ n ih=>
   simp only [visit] at hp
   split at hp
   ·
     split at hp
     · contradiction
     next hn=>exact (hh.split (k%8)).elim (fun h=>ih h hn) (fun h=>ih h hp)
   exact hf _ _ hh hp
def seed (i j:ℕ) (w:Bool):Tile:=
 ⟨⟨i,j+1⟩,if w then ⟨i+1,j+1⟩ else ⟨i,j⟩,
   if i=j then ⟨i+1,j+1⟩ else ⟨i+1,j⟩,1,0,200⟩
def fromData (a:ℕ→ ℕ):Table:=
 fun i j k=>
   let z:=fun n=>(((a i >>> (36*n)) % 68719476736:ℕ):ℤ)-34359738368
   if k=0 then
     if j=0∨16≤ j then 0 else if j=8∧i%5=0 then 1000000000 else z (2*j-1)
   else if j=16 then z 31 else if j=8∧k=1 then z 16+z 32 else z (2*j)
def puF (s:Fr):=rat 1 2*s+(1+s)*(rat 1 2+rat 1 2*s+rat 9 10*s^2)*s
def zuF (s:Fr):=1+s*(rat 1 2+rat 1 2*s+rat 3 4*s^2)
def sh0 (neg:Bool) (s y:Fr):=
 if neg then rat (99595) 100000+y*(rat (-14730) 100000+y*(rat (-184640) 100000+y*rat (-64930) 100000))+s*(rat (2440) 100000+y*rat (24350) 100000)
 else rat (99455) 100000+y*(rat (-23370) 100000+y*(rat (-34900) 100000+y*rat (-69440) 100000))+s*(rat (1820) 100000+y*rat (-107350) 100000)
def sh1 (neg:Bool) (s y:Fr):=
 if neg then rat (78075) 100000+y*(rat (54930) 100000+y*(rat (-41230) 100000+y*rat (-21070) 100000))+s*(rat (-59350) 100000+y*rat (63330) 100000)
 else rat (90105) 100000+y*(rat (47830) 100000+y*(rat (-211080) 100000+y*rat (74060) 100000))+s*(rat (-37340) 100000+y*rat (-34560) 100000)
def factor (neg:Bool) (s y:Fr):=if neg then 1+6*s*rk s y else 1
def shR (s L u P:Fr) (b:Bool):=
 if b then P-rat 251 250*puF s*L*u else 0
structure Line where
 a:Fr
 b:Fr
abbrev Family:=ℕ→ Line
def lines (w:Table) (j:ℕ) (s q:Fr):Family:=
 fun i=>⟨spline w i j s q,fees s (q*rat 1 8-1) i⟩
def Line.atF (l:Line) (x:Fr):=l.a-l.b*x
def Line.atR (l:Line) (p:At) (u:ℝ):=ev p l.a-ev p l.b*u
def blend (q:ℕ) (l r:Line):Line:=
 let t:=rat (q%256:ℕ) 256
 ⟨l.a+t*(r.a-l.a),l.b+t*(r.b-l.b)⟩
def pick (f:Family) (j:ℕ):=
 if j<5 then f j else blend (j/25) (f (j%5)) (f (j/5%5))
def goal (f:Family) (x:Fr) (i j:ℕ):=
 let G:=(f i).atF x
 if j=0 then G else G+rat (j/5:ℕ) 65536*(G-(f (j%5)).atF x)
structure Policy where
 V:Fr
 A:Fr
 B:Fr
 Z:Fr
 w:Fr
 d:Fr
def payCore (ck:Fr→ Bool) (A B U V w d Z:Fr) (l r:Line) (t:Option Line):=
 let o:=t.getD r
 let a:=w+A*l.b
 let b:=Z+A*l.a-U*a
 ck a && ck (b+B*r.a) && ck (b+B*o.a+(a+d-B*o.b)*V) &&
   (t.isNone || ck (b*(r.b-o.b)+(r.a-o.a)*(a+d)+B*(o.a*r.b-r.a*o.b)))
structure Rule where
 ref:ℕ
 flip:Bool
 cap:Bool
 l:ℕ
 r:ℕ
 t:ℕ
 j:ℕ
 rest:ℕ
def readRule (i k:ℕ):Rule:=
 let a:=k%16
 let z:=k/16
 if a<5 then ⟨a,false,false,0,0,0,0,z⟩ else
 if a=5 then ⟨i,false,false,i,i,i,0,z⟩ else
 let r:=decide (z%2=1)
 let c:=decide (z/2%2=1)
 let x:=z/4
 if a=6 then ⟨i,r,c,x%5,x%5,x%5,0,x/5⟩ else
 if a=7 then ⟨i,r,c,x%5,x/5%5,x/25%5,0,x/125⟩ else
 if a=8 then ⟨i,r,c,x%6400,x%6400,x%6400,0,x/6400⟩ else
 if a=9 then ⟨i,r,c,x%6400,x/6400%6400,x/6400%6400,0,x/40960000⟩ else
 if a=10 then ⟨i,r,c,i,i,i,x%524288,x/524288⟩ else
 if a=11 then ⟨i,r,c,x%5,x%5,x%5,x/5%524288,x/2621440⟩ else
 ⟨i,r,c,x%6400,x/6400%6400,x/40960000%6400,x/262144000000%524288,x/137438953472000000⟩
def second (F:Family) (r t:ℕ):=if t=r then none else some (pick F t)
def Policy.apply (ck:Fr→ Bool) (a:Policy) (M L R:Family)
   (x l r:Fr) (i:ℕ) (f:Rule):=
 let U:=2*x
 let Z:=a.Z-2*a.V*goal M x i f.j
 if f.flip then payCore ck a.B a.A U (if f.cap then 1+l else U)
     (0-a.d) (0-a.w) Z (pick R f.l) (pick L f.r) (second L f.r f.t)
 else payCore ck a.A a.B U (if f.cap then 1-r else U)
     a.w a.d Z (pick L f.l) (pick R f.r) (second R f.r f.t)
def contest (ck:Fr→ Bool) (a:Policy) (M L R:Family)
   (x l r:Fr) (q:ℕ→ Rule):=
 (List.range 5).all (fun i=>
   let j:=(q i).ref
   if i==j then a.apply ck M L R x l r i (q i) else decide (j < 5) && ((q j).ref == j) && ck ((M j).atF x-(M i).atF x))
def Policy.bills (ck:Fr→ Bool) (a:Policy) (M L R:Family)
   (x l r:Fr) (k:ℕ):=
 let b:=readRule 0 k
 let c:=readRule 1 b.rest
 let d:=readRule 2 c.rest
 let e:=readRule 3 d.rest
 let f:=readRule 4 e.rest
 let q:=fun i:ℕ=>if i=0 then b else if i=1 then c else if i=2 then d else if i=3 then e else f
 if contest ck a M L R x l r q then f.rest else 0
def input (i:ℕ):=([
2078154602441967007041402932511239748063723622982144928456376693084136042608242819637807103915777199375226632553409004014374000548010171589734320935654286359492741013018714161588361634978820902735712621249853867760690014866537909141456213548635137349184942025991947879585491490861941018192961798822666588175809757633755126754772534342964642343342737385948484,
2101036382962563724430534366275881153496745080636478643789080028509511644218528962427582060937512624465706886386410820462184380661678889460375318006130214792461139238575122635640724971722412411431927457182555288518261363494780710070976863160831517455530135552618555641830140848053704444679125107451602611644970187061674690523310922302842072010093020127112516,
2102722177976716440492054830423489732206094980666241661878416811519081115554099970923793678400480901558534596049650370800364925812375412316673878522231746454526714877853030956140320805478984750644908627165930979919009590973356471411103432195903537837074196612144088574117404410754425069761203725740474123899202602859098494151159266986994571872303034519628100,
2102108532545574013583838982455968544053152094179694014358136258992912605456768888301469810687787805861363855022795126223274163953249726669377815523713069740709730978402814982876870583879892767056534702511757582192024407853740527812077070353430684124510486748873417625178407841475534885239554273087667925014027109459101921206547715007487358751593042969950532,
2101865168043858560828765811612432274280418347824817703545016437429455754323482538442409187762661526063301714286647713199728824886243881477298229089504780082283948440450653217683063083654970291680565361544993077727279167385709689181211087266420726852153260979681186687948363613942776692388122056275764140689585476052607570163368054558103010553221610695575876,
2103005120239739417519984059931891943486626678658530744453069309229388269021304714336090744951905124326849181973982629628447340948231267704987057535203729767564911682776852415724630430019873962088090178299287350685552162928258198049661647034825940359414451693415749536890298535310377479134407482170659691234170763434172471353066383532812941223527811365790066,
2105775698941491600211170448813683642681655186258302219965738856650643556460397145007527278606691547947631080044264526670108519537307065172596086288028165179530712641297678720705662308285415458807754356269842709229695849300719335753726465544997058075642591499641915846527113257092209484455610170127617941199140588178714832112517908370308602269331165001057906,
2100623641462506950546993439778302689198816632009039598910036966899737393554362755818408661193652917858313946745089393919475342066940744876806825463017113510871516963568342055139052364614760854340833010001898564002086652492829153594767530518300878579165040763485895783770372192497717680654507215964892510172704376046180847879031533447190718757077249048444402,
2102027563934880401350996860349526888559359921404142835359519253801881541050552697682403685026328464468900313544220452708856756193909865520001682742001440324824731137253366454898797729431627761136225736715081588703499685427125014024119232468758612497995801230511540378191409823649023024915671768399115816137925399151607336436463948852202645705065102753351666,
2101865168044323289255753907933444127857962003560433783526997509011661229835893539164751271744088537936867280963960451634765815792149876858027761780845033564290370058198137676406154614355256309038643884793405145492447076370754020686286653611975228427666853200478971219675306429893156339772250043626590550264015218701315299384911577564285695670274714350555634
]:List ℕ)[i]?.getD 0
def refTable:=fromData input
structure Gate where
 w:Fr
 W:Fr
 V:Fr
 C:Fr
 d:Fr
 E:Fr
 F:Fr
def gate (m x s H:Fr) (j l:Jet):=
 let u:=rk s (m+x)
 let U:=(1+rat 1 2*s)^2
 let D:=u-rk s m
 let g:=U*H*(s+H)
 let t:=j.g-s*j.d*u
 let T:=l.g-s*l.d*u
 let q:=j.r+g*j.c
 let Q:=l.r+g*l.c
 let w:=D*q-2*H*U*t
 let W:=2*H*U*T-D*Q
 Gate.mk w W (T*q-t*Q) (W*j.c+w*l.c) (W*j.d+w*l.d) (W*j.e+w*l.e) (W*j.f+w*l.f)
def Gate.cast (u:Gate) (s H:Fr):Frame:=
 ⟨u.V,u.V-(H*u.C+s*u.d),u.V+s*u.d,u.C⟩
def Gate.rest (u:Gate) (m x s H:Fr):=
 let a:=u.cast s H
 let y:=rk s m*s*(1+rat 1 2*s)^2*H*u.V
 [u.w,u.W,u.V-rat 1 100000000*s^4,u.C,a.a,a.b,
   u.E*H-s*((rk s (m-x)+rk s (m+x)-2*rk s m)*u.V+s*u.d*(rk s (m+x)-rk s (m-x))-H*u.C*rk s (m-x)),
   u.C-6*u.E,u.F+4*y,u.F+rat 199 50*y]
def zL (s:Fr):=s+rat 1 2*s^2
def zU (s:Fr):=s+rat 56 100*s^2
def trig (z l:Fr):=rat 1 8+(rat 33 40-rat 39 50*z)*l
def prof (z l:Fr):=(1-l^2)*((412337-136987*l+12825*l^2+50962*l^3+32664*l^4)+
 10*z*((0-39000)+100313*l+31415*l^2-44741*l^3-23147*l^4))*rat 1 1000000
structure Aux where
 v:Fr
 a:Fr
 h:Fr
 w:Fr
 b:Fr
 c:Fr
 e:Fr
 f:Fr
def augF (s m x:Fr) (neg h:Bool) (a:ℕ):=
 let z:=zU s
 let q:=(1-z)^2
 let k:=rk s m
 let e:=if neg then 0 else k
 let f:=if neg then k else 0
 let b:=1+s-rat 6 25*s*e
 let c:=1+(rat 199 50*e+4*f)*s^2*(1+rat 1 2*s)^2
 let H:=if h then e*(rat 9 25+5*zL s) else 0
 let A:=q+6*s*f+(if a=0 then 0-2*s*z*H else if a=1 then 2*s*H else 0-2*s*rat (a-2:ℕ) 256)
 let V:=if a=0 then q-2*s*z*trig (zL s) (m-x) else if a=1 then q+2*s*trig z (m-x) else q
 Aux.mk V A H (1+6*s*rk s (m+x)) (b+6*s*k) c e f
def Aux.test (u:Aux) (ck:Fr→ Bool) (s m x:Fr) (M:Family) (R:Fr):=
 let z:=zU s
 let k:=rk s m
 let b:=1+s-rat 6 25*s*u.e
 let d:=(u.v-u.a)*(1-z)^2+6*s*u.f*u.v
 let w:=u.v*u.w
 let Y:=w*(2*u.c*x)+u.v*u.b*R
 let L:=fun t=>u.w*u.a*prof t (m-x)
 allPos ck [u.v-rat 1 4,u.a,u.v-u.a,u.w-rat 1 2,u.b,u.e,0-u.f,k-(u.e+u.f),
   u.h,u.e*(rat 9 25+5*zL s)-u.h,d,b*u.w-u.b,
   (b+6*s*k)*u.w-u.b*(1+6*s*rk s (m+x)),
   1+(rat 199 50*u.e+4*u.f)*s^2*(1+rat 1 2*s)^2-u.c] &&
 [zL s,z].all (fun t=>
   let q:=2*s*(u.a*trig t (m-x)-u.v*u.h)
   ck (d-q) && ck (d+z*(2*s*(u.a*trig t (m-x)))) &&
   (List.range 5).all (fun i=>ck (Y-w*(2*(M i).atF x)+L t)))
def cosF (i:ℕ):=rat ((65536:ℤ)-(i:ℤ)^2) (65536+i^2) (by omega)
def sinF (i:ℕ):=rat (512*(i:ℤ)) (65536+i^2) (by omega)
def radF (s c t:Fr):=
 c-s*(rat 1 2+rat 1 2*s+rat 9 10*s^2)*(1-c)-
   puF s*(t*(1+t)*rat 1 4)*(1+rat 11 20*c*zU s)
def polF (s m x:Fr) (i a:ℕ):=
 let t:=cosF i
 let d:=radF s (sinF i) t
 let k:=rk s m
 let e:=if a%4=1 then k else 0
 let f:=if a%4=2 then k else 0
 let u:=t-rat 2 25*s*e
 let v:=1+s*d-rat 6 25*s*e
 let b:=decide (a/4%2=0)
 let h:=decide (a/8%2=0)
 Aux.mk (if b then 1 else 1+6*s*rk s (m-x)) (if b then u else u+6*s*k) 0
   (if h then 1 else 1+6*s*rk s (m+x)) (if h then v else v+6*s*k)
   (d+(rat 199 50*e+4*f)*s^2*(1+rat 1 2*s)^2) e f
def Aux.join (u:Aux):=Frame.mk (u.v*u.w) (u.a*u.w) (u.b*u.v) (u.c*(u.v*u.w))
def Aux.testP (u:Aux) (ck:Fr→ Bool) (s m x:Fr) (i:ℕ):=
 let t:=cosF i
 let d:=radF s (sinF i) t
 let k:=rk s m
 let a:=t-rat 2 25*s*u.e
 let b:=1+s*d-rat 6 25*s*u.e
 decide (0 < i∧i≤256) &&
 allPos ck [u.v-rat 1 2,u.a,u.w-rat 1 2,u.b,u.e,0-u.f,k-(u.e+u.f),
   a*u.v-u.a,b*u.w-u.b,(a+6*s*k)*u.v-u.a*(1+6*s*rk s (m-x)),
   (b+6*s*k)*u.w-u.b*(1+6*s*rk s (m+x)),
   d+(rat 199 50*u.e+4*u.f)*s^2*(1+rat 1 2*s)^2-u.c]
def plF (s:Fr):=rat 1 2*s+(1+s)*(rat 1 2+rat 1 2*s+rat 3 4*s^2)*s
def paired (a b:Frame) (s m x:Fr) (neg h r:Bool):=
 let y:=m-x
 let E:=rat 1 2*(b.a*a.v-a.a*b.v)
 let H:=rat 1 2*(a.c*b.v-b.c*a.v)
 let B:=if r then b.b*a.v else a.b*b.v
 let T:=if h then sh1 neg s y else sh0 neg s y
 Policy.mk (a.v*b.v) (a.a*b.v) B ((a.c*b.v+b.c*a.v)*x+E*T)
   (H*(1-2*s*plF s)-(if h then (if neg then E else rat 7 10*E) else 0)) (H*(1-2*s*puF s))
def matchF (a b:Frame) (r:Bool) (ck:Fr→ Bool):=
 let Y:=b.b*a.v-a.b*b.v
 ck (b.a*a.v-a.a*b.v) && ck (a.c*b.v-b.c*a.v) && ck (if r then 0-Y else Y)
def unitF (a:Frame) (x:Fr):Policy:=⟨a.v,a.a,a.b,2*a.c*x,0,0⟩
abbrev Deck:=ℕ→ Ray
def rayN (s h:Fr) (L:Deck) (g e b:ℕ):=
 wing s h (L (if b=0 then g else 126+g)) (L (if b≠0∧e=0 then 126+g else 7*e+g))
def spanH (h:ℕ):=
 let f (i:ℕ):=Term.num (h >>> (12*i) % 4096)
 ((Fr.leaf (1+f 0+f 2*Term.X+f 4*Term.Y+(f 1+f 3*Term.X+f 5*Term.Y)*Term.Z) (128) (1) (1) (by decide) (by change 1≤1∧1≤1∧1≤1∧0≤0;decide)):Fr)
def scaleN (x:Fr) (n:ℕ):=if n≥8192 then spanH (n-8192)*x else if n<4096 then rat (n+1:ℕ) 128*x else rat (n-4095:ℕ) 1024
def gateN (s m x:Fr) (L:Deck) (n g j e b:ℕ):=
 let h:=scaleN x n
 gate m x s h (rayN s h L g e b) (rayN s h L j e b)
def oldDeal (L:Deck) (s m x:Fr) (ck:Fr→ Bool) (j:ℕ):=
 let n:=j/2
 if j%2=0 then
   let i:=n%256+1
   let t:=polF s m x i (n/256%16)
   Ticket.mk t.join (t.testP ck s m x i) (n/4096)
 else
   let k:=if n%8192=0 then 8192+n/8192%2^72 else n%8192
   let d:=if n%8192=0 then n/8192/2^72 else n/8192
   let h:=scaleN x k
   let a:=gateN s m x L k (d%7) (d/7%7) (d/49%18) (d/882%2)
   Ticket.mk (a.cast s h) (allPos ck (a.rest m x s h)) (d/1764)
def freePick (L:Deck) (s m x:Fr) (ck:Fr→ Bool) (n:ℕ) :=
 let H:=rat (n%4096+1:ℕ) 128
 let d:=n/4096
 let z:=d/1764
 let k:=1+z%32
 let w:=decide (z/32%2=1)
 let size:=(if w then 9 else 6)*k
 let gap:=z/64
 let t (i:ℕ):=wideFr (gap >>> (size*i)) k w
 let atRay (i:ℕ):=rayN s (H*x) L i (d/49%18) (d/882%2)
 fTicket s m x H (t 0) (t 2) (t 3) (t 1) (t 4)
   (atRay (d%7)) (atRay (d/7%7)) ck (gap >>> (5*size))
def deal (L:Deck) (s m x:Fr) (ck:Fr→ Bool) (j:ℕ) :=
 if j%2=0 then oldDeal L s m x ck (j/2) else freePick L s m x ck (j/2)
def miniPick (L:Deck) (s m x:Fr) (ck:Fr→ Bool) (n:ℕ) :=
 let H:=rat (n%4096+1:ℕ) 128
 let d:=n/4096
 let z:=d/1764
 let k:=1+z%32
 let w:=decide (z/32%2=1)
 let size:=(if w then 18 else 6)*k
 let gap:=z/64
 let atRay (i:ℕ):=rayN s (H*x) L i (d/49%18) (d/882%2)
 miniTicket s m x H (miniFr gap k w) (miniFr (gap >>> size) k w)
   (atRay (d%7)) (atRay (d/7%7)) ck (gap >>> (2*size))
def chooseOne (L:Deck) (s m x:Fr) (ck:Fr→ Bool) (j:ℕ) :=
 if j%2=0 then deal L s m x ck (j/2) else miniPick L s m x ck (j/2)
def testPay (L:Deck) (cf cp:Fr→ Bool) (s m x:Fr) (i:ℕ) (M P Q:Family)
   (t:ℕ):=
 let n:=t/8
 let l:=m-x
 let r:=m+x
 if t%8=4 then
   let u:=augF s m x (n%2=1) (n/2%2=1) (n/4%64)
   if u.test cf s m x M (Q 0).a then n/256 else 0
 else
   let a:=chooseOne L s m x cf n
   if a.ok then
     if t%8=5 then (unitF a.frame x).bills cp M P Q x l r a.next
     else
       let b:=deal L s m x cf a.next
       let w:=decide (b.next%2=1)
       if 4≤ i∧i < 12∧b.ok=true∧matchF a.frame b.frame w cp=true then
         (paired a.frame b.frame s m x (i<8) (t%8=7) w).bills cp M P Q x l r (b.next/2)
       else 0
   else 0
def job (L:Deck) (w:Table) (i j:ℕ) (b:Bool) (t:Tile) (k:ℕ):=
 let o:=(i+j+(if b then 1 else 0))/2
 let s:=t.noise
 let l:=t.view Node.u
 let r:=t.view Node.v
 let q:=(l+r)*rat 1 2
 let x:=(r-l)*rat 1 16
 let m:=q*rat 1 8-1
 let n:=k/8
 let cf:=site (16*(n/1024%64+1)) (n%32) (n/32%32) (n/65536%2)
 testPay L cf cf s m x i (lines w o s q) (lines w i s l) (lines w j s r) (k%8+8*(n/131072))
def rayBlock (i:ℕ):=([
0x1b0000008b0000004500000005400000800000fbf04a20dacc0c6e79f267d000002000004153d80000002e000001160000008a0000000a800001000001fa13e43ac85829be5387d9e000004000008261600000001c0000022c00000114000000050000020000040a5c38655cd1264da554854000008000010445c00000002800000458000002280000000a0000040000084b22d0b361226aa5ca6cf580000100000207724000000050000000100000045000000454000008000011ce3ae17aaa4701d991704b00000200000408ca0,
0x170000008b0000004500000005400000800000fd6c161e5034152a49c7a95009c42003e84130b00000002e000001160000008a00000002800001000002041fac34caf885d032c4efe013884007d08222e0000000140000022c00000114000000050000020000042374885deaf11aa5e56bd4c02710800fa103b9200000005800000058000002280000000a0000040000078dbf1261c5de61495e58fb800001000002169540000001b0000008b0000004500000001400000800000f989d62ae3840de81a4618d0000020000041b580,
0x170000008b0000004500000005400000800000fd5ffa1d306c13b439c776affb1e200bb84130b00000000e000001160000008a0000000280000100000205524c3265b88b44d2ba069ff63c4017708222e0000000140000022c000001140000000500000200000425d9c8591f31258ee55602bfec78802ee103b920000000d800000458000002280000000a000004000007cd54f15d6ba04d1b528a78804e21001f420dac0000000130000008b0000004500000001400000800000fc67a621b1ec0fbf39f0503009c42003e84153d8,
0x170000008b0000004500000005400000800000fea7161f970c16f859cd9e901676200dac4130b00000002e000001160000008a0000000280000100000202329c38a518517af32d9a602cec401b588222e0000000140000022c000001140000001500000200000420717863f0f0edfda5c5254059d88036b103b920000000d800000458000002280000000a000004000007cf55f1564f2055b6d2714c7fd8f1005dc20dac00000001f0000008b0000004500000005400000800000fc53b6209e1c0c9879f3758ffb1e200bb84153d8,
0x170000008b000000450000000540000080000104263a1e4034277139ac78f02710201f404111700000000a000001160000008a0000000a80000100000212afbc359ae8731912fe0ce04e20403e8081dc90000000140000000400000114000001150000020000045bc6a8a26bf19d5da4e200409c40807d01023280000000d800000458000002280000000a000004000007cf07716847dfe16b53850980b3b1006d620dac0000000130000008b0000004500000005400000800000fd1b0223083c0e06c9fa96d01676200dac4153d8,
0x50000008b00000000000000014000008000017c74e21b773c702df9752fd084d02057e4408ca00000000a000001160000008a0000000280000100000238a3643a9a88eead92c12ce08aac40791881dc900000001400000004000001140000011500000200000449df48dd0ad176eba55f8f41155880f2310232800000009800000458000002280000002a000004000007f9cef125dda09442d0003b81388100fa020a9ec000000170000008b000000450000000540000080000101978a2146141e4989d1d2902710201f404130b0,
0x70000008b000000450000000140000080000102d16a18e27c40fdc9664c8ff34e201b584111700000000a000001160000008a00000002800001000002133d6c2beec8897e32bd93dfe69c4036b081dc90000000040000000400000114000001150000020000044be59899135176b864d142bfcd38806d610232800000005800000458000000000000000200000400000baf271144a72997134ba97e84268102bf22098580000000b0000008b0000000000000000400000800001788ce22344e519fb69752fd084d02057e440ee48,
0x50000008b000000450000000540000080000108d2ee178ef43e90196b27f004e220177040ee4800000016000000160000008a00000002800001000001e5fc9c97a5679ea87793c71fe69c4036b085a5500000002c0000022c0000011400000005000002000003e9a448aa5770116ca97370bfcd38806d6106d600000000f800000458000002280000002a000004000007e763f101152076d14f86227f9a7100dac20a9ec000000170000008b0000004500000005400000800000fdea1e1cba5c151619c647eff34e201b584130b0,
0xb0000000b0000004500000001400000800000f25b8a4d3823c903bbd69ff004e220177042d2a800000036000001160000008a00000002800001000001f4a98c576248103014af706009c4402ee0836b000000005c0000022c0000011400000015000002000003f4330886835039c6a7d833c01388805dc1054f60000000b800000458000002280000002a000004000007f0c810f198e0ac6b4e506f80271100bb8209858000000170000008b00000045000000014000008000010205a21a79e43acec972aa9004e2201770411170,
0x1b0000008b0000004500000001400000800000fbb7ce1f40fc133209dfa66ff15a1ff63c4153d80000003e000001160000008a00000002800001000001f9b1cc3756e83e5f9353d11fe2b43fec788261600000001c0000022c00000114000000050000020000040dc0185e947156a1e4f3dcbfc5687fd8f10445c00000002800000458000002280000000a00000400000851ea90a5d162cb4e49aba47f8ad0ffb1e207724000000010000000100000045000000454000008000011e5c2612b4647246d90c8e0ff15a1ff63c408ca0,
0x50000008b0000004500000001400000800001095d46167a244c4a994fb2f000002001f440ee4800000026000001160000008a00000002800001000001f93784444b98246433db3ba01f404007d082a7b00000005c0000022c0000011400000015000002000003f6e6387b71105262a72f00403e80800fa104c2c0000000b800000458000002280000000a0000040000080ddf70d86a61e815cb7215807d01001f42088b8000000050000008b000000450000000140000080000108947e180bdc43e8696077500fa02003e840ee48,
0x500000001000000450000004540000080000115f5c62d753c652fd942f6b035b6202904408ca000000036000001160000008a00000002800001000001f3364c55d8481bfc348cb66000004003e8836b000000006c0000022c0000011400000015000002000003f002388397303031e7ce6cc000008007d1054f60000000b800000458000002280000002a000004000007e8d1b0eb7960a3e94e2902800001000fa209858000000070000008b0000004500000001400000800001028ffa19650c48894957359000002001f4411170,
0x50000000100000000000000454000008000013ec70a1eb5146713f957e3d05cc6203c8c408ca000000026000001160000008a0000000a8000010000020399744c49d831373407ce606b6c40520882a7b00000005c0000022c000001140000001500000200000413c7888b06b08bda276b48c0d6d880a41104c2c00000002800000458000002280000002a00000400000845a830fe7a2156dccdd73d81adb1014822088b8000000050000008b00000045000000054000008000010f18961c43fc44925986a8d035b620290440ee48,
0x170000008b0000004500000005400000800000ffb4be20594419a5a9cf8af01e462013884130b00000002e000001160000008a0000000a80000100000203973c3a9798462413500f203c8c4027108222e0000000140000022c0000011400000015000002000004200cd8678650d91a65f2fac07918804e2103b9200000002800000008000002280000022a000004000008c905d115e6a35f98495f8e80f231009c42046500000008b0000008b00000000000000004000008000013e8e321f241cc29a6957e3d05cc6203c8c40ee48,
0x70000008b000000450000000140000080000102516619e25c449f195f09f003e82005dc4111700000000a000001160000008a00000002800001000002123d642deed890c0d2af0ea007d0400bb881dc90000000140000000400000114000001150000020000046c5cf86c4911b6afa4752f400fa08017710232800000009800000458000002280000000a000004000007d2f1716dee1fea55d3946380f231009c420dac0000000130000008b0000004500000005400000800000fdf2aa23c7c4109bd9fbb9101e462013884153d8,
0x170000008b00000045000000014000008000010189261b72dc3472697f63500fa0200fa04111700000000a000001160000008a0000000a80000100000210d41c30c1787b57b2d9e0e01f40401f4081dc900000006c0000022c0000011400000005000002000003e6f418ad1c90317de92cbb400fa080177106d6000000009800000458000002280000002a000004000007e21e710a486067534fa1ae801f41002ee20a9ec000000170000008b0000004500000005400000800000fd5d761dd26c155b09c5baf003e82005dc4130b0,
0x50000008b000000450000000140000080000109a5ea15e8fc4f0ba94a30cffa242001f440ee480000000a000000020000008a0000008a800001000002379dfc3133c8db55523238dff4484003e88119400000006c0000022c0000011400000005000002000003e82608b18c500dbd698532c03e80803e8106d6000000009800000458000002280000002a000004000007e7ea91133e607f314fa692807d01007d020a9ec000000170000008b0000004500000005400000800000fe4d2a1f0614161279cc2af00fa0200fa04130b0,
0x5000000010000004500000045402595802ce50f8b422911246227f9062f30000020000040659000000016000001160000008a00000002800001000001f32d6c551038190254907d5ff4484003e8836b000000007c0000022c0000011400000015000002000003efef388149b0393c27b6123fe8908007d1054f60000000b800000458000002280000002a000004000007e758b0e7bfe09448ce372f7fd121000fa209858000000070000008b000000450000000140000080000102d89e18d3c44b4a5951b36ffa242001f4411170,
0xb0000008b00000045000000013ff23880dd88fbce4e284b940ff77a151010000020000041731800000036000001160000008a0000000a80063100e801fc5b5c3ae4383385f368c96000004000008242200000005c0000022c00000114000000150027ca013713fe445862d8d08d7e25fb73c0000080000103e8000000003800000458000002280000000a00c65401c6981c2c10ad0161f897ca11df80000100000207148000000050000008b00000045000000054033f5801bef0daad61173ac4e85f92818b0000020000040b3b0
]:List ℕ)[i]?.getD 0
def page (j:ℕ):Ray:=
 let n:=rayBlock (j/5) >>> (335*(j%5))
 let a:=fun k=>((n >>> (23*k))%8388608:ℕ)-(4194304:ℤ)
 ⟨1000000,a 0,a 1,a 2,a 3,a 4,a 5,a 6,a 7,a 8,(n >>> 207)%2^128⟩
def bookIndex (i:ℕ):=((0xbd76e5bb564058af5aad4a602951a13e700013664b95264008f1a2c487080000000041800003f7cf5e3b00e9cb86ed800000d5a33640000062c17ae5ab15aa52a13804c9522344850000000f803c74000000001c360001a3260b960054a132444000203c70d180000b142440700182840608080 >>> (7*(i%133)))%128)%95
def book (i:ℕ):=page (bookIndex i)
def Tiling (f:Tile→ ℕ→ ℕ) (t:Tile):=
 ∀ {l r s:ℝ} {q:Prop},t.has l r s →
   (∀ x:Tile,∀ j,x.has l r s→ f x j ≠ 0→ q)→ q
def leafCode (k:ℕ):=k%8+8*((0x720fa6b71a95aab1a6a593d175e834d4165a0e392c0e53acc1a5e0ea0b6df83692986211acb7926367b206e2e2aa717538a41c6e1237181c8c46b5a4e0f35091495ab31b518d18a5d15baaade414822c68d6288b14594eb706da8368b20560f1cd69983e8320396b2b071982e92dc3d8d20c5505bcec5c722e18c51b8c47b5a66129ac69882e82565e0b26d5126a8ccac418d1cc5535bc929c6a2e98b65c836bad9516f26a5978c46b54514e31170f62a8adf4990a2a618958c4624d4e3518906a87354662ea6c6ce6347a9d556c22a70f5208b545656a8b6105387b55412ca4c69252c6291760d1aa5d25bcbcac5a0f31078e52e7b1a3548acb60c6a8cc63356c2f07969588296454b9cb60f52e9ad9458d18d68e522831b496ca2b64f5b282d9414c >>> (k/8%256*17))%131072)+(k/2048)*1048576
abbrev L {f:Tile→ ℕ→ ℕ} {t:Tile} (k:ℕ) (h:accept f t (leafCode k)=true:=by decide +kernel):Tiling f t:=
 fun ht hf=>visit_ok ht hf h
abbrev B {f:Tile→ ℕ→ ℕ} {t:Tile} (i:ℕ)
   (a:Tiling f (t.split i true)) (b:Tiling f (t.split i false)):Tiling f t:=
 fun ht hf=>(ht.split i).elim (fun h=>a h hf) (fun h=>b h hf)
abbrev P {f:Tile→ ℕ→ ℕ} {t:Tile} (i j k:ℕ)
 (h:accept f (t.split i true) (leafCode j)=true:=by decide +kernel)
 (g:accept f (t.split i false) (leafCode k)=true:=by decide +kernel):Tiling f t:=
 B i (L j h) (L k g)
abbrev LB {f:Tile→ ℕ→ ℕ} {t:Tile} (i j:ℕ) (b:Tiling f (t.split i false))
 (h:accept f (t.split i true) (leafCode j)=true:=by decide +kernel):Tiling f t:=
 B i (L j h) b
abbrev BL {f:Tile→ ℕ→ ℕ} {t:Tile} (i:ℕ) (a:Tiling f (t.split i true)) (k:ℕ)
 (g:accept f (t.split i false) (leafCode k)=true:=by decide +kernel):Tiling f t:=
 B i a (L k g)
def Square (i j:ℕ) (b:Bool):=Tiling (job book refTable i j b) (seed i j b)
def More (i:ℕ):ℕ→ Prop
 | 0=>True
 | n+1=>Square i (15-n) false∧Square i (15-n) true∧More i n
def Row (i:ℕ):=Square i i false∧More i (15-i)
end Packed.Four.Fr
namespace Packed.Four
def rayHom (y a v w q D C G E P d l t s i j:Term):=
 let N:=2*y*a*w+v*(a^2-y^2)
 let Y₀:=a+y
 let J:=2*Y₀*w+v*(a-y)
 let T:=q*w*(a^2-y^2)
 let A:=5*N*D+2*T
 let H:=5*N*D+7*T
 let Z₀:=A*H
 let W:=G*Z₀+5*N*D*(i*H+5*N*D*j)
 let δ:=(C-6*G)*Z₀+5*N*D*(d*H+5*N*D*l)
 let R:=C*Z₀+5*N*D*(t*H+5*N*D*s)
 let U₀:=q*J*N*D*w
 let B:=q^2*J*y*Y₀*w^2
 let c0:=N*Y₀*R*D^2*w^2+q*v*(N*D+T)*Y₀*Z₀*w*C
 let e0:=a^7*(c0-U₀*δ+B*C*Z₀)
 let e1:=a^6*(U₀*Y₀*(δ-(C*Z₀+W))-B*y*(C+E)*Z₀)
 let e7:=U₀*Y₀*W*(a^6+y^2*a^4+y^4*a^2+y^6)+Z₀*(B*y^7*E-
   J*N^2*Y₀*(a^4+y^2*a^2+y^4)*D^2*P)
 (e0,e1,e7)
def rayRep (hi:Bool) (u h:Seg) (b:Ray):=
 let n:=h.num .Y
 let m:=h.den .Y
 rayHom (u.num .X) (u.den .X) .Z (10*(1+Term.Z))
   (if hi then m else n) (if hi then m-n else m)
   (ti b.c) (ti b.g) (ti b.e) (ti b.p) (ti b.d) (ti b.l) (ti b.r) (ti b.s) (ti b.a) (ti b.b)
def rayVertex (p:Term × Term × Term) (a b c:ℕ):=
 (Term.num a*p.1+Term.num b*p.2.1+Term.num c*p.2.2).bench 139 15 5 6 450
def rayChecks (p:Term × Term × Term):=
 rayVertex p 1 0 0 &&
 rayVertex p 98 45 0 &&
 rayVertex p 56994316288 33399214080 1196015625 &&
 rayVertex p 23938706176 15690851520 1196015625 &&
 rayVertex p 844945024 607178944 79734375 &&
 rayVertex p 187021142 147101733 33480783 &&
 rayVertex p 14883829037 12478848246 4285540224 &&
 rayVertex p 36840492073 32581280847 15309000000 &&
 rayVertex p 14883829037 13865386940 8960000000 &&
 rayVertex p 1066539929 1042177082 896000000 &&
 rayVertex p 1 1 1
def rayTest (hi:Bool) (p:Ray) (i:Seg) (bits:ℕ):ℕ→ ℕ→ Seg→ Bool
 | 0,_,j=>rayChecks (rayRep hi i j p)
 | n+1,k,j=>if (bits >>> k)%2=1 then
     rayTest hi p i bits n (k*2) j.left && rayTest hi p i bits n (k*2+1) j.right
   else rayChecks (rayRep hi i j p)
def hCases (hi:Bool) (p:Ray):=
 let r:=if hi then 64 else 0
 rayTest hi p ⟨0,2⟩ (p.bits >>> r) 5 1 ⟨0,1⟩ &&
   rayTest hi p ⟨1,2⟩ (p.bits >>> (r+32)) 5 1 ⟨0,1⟩
def hRegion (p:Ray):=hCases false p && hCases true p
end Packed.Four
namespace Packed.Four.Fr
def shSeed (i j:ℕ) (w:Bool):Tile:=
 ⟨⟨i,j⟩,⟨i+1,j+1⟩,if w then ⟨i+1,j⟩ else ⟨i,j+1⟩,1,0,200⟩
def shList (w:Table) (i j:ℕ) (t:Tile) (b:Bool):=
 let l:=t.view Node.u
 let y:=t.view Node.v*rat 1 8-1
 let m:=l*rat 1 8-1
 let u:=y-m
 let s:=t.noise
 let P:=spline w 0 i s l
 let A:=factor (j < 8) s y
 let L:=factor (8≤ i) s m
 let R:=shR s L u P b
 let D:=A^2*(R^2+(2*L*zuF s*u)^2)
 let c:=2*A*L*puF s*u
 [R,D-(L*sh0 (j < 8) s y+c)^2,D-(L*(sh1 (j < 8) s y+(if j<8 then u else rat 7 10*u))+c)^2]
def shTest (w:Table) (i j:ℕ) (t:Tile) (k:ℕ):=
 let test:=if j < 8 then pos 380 13 13 13 else if i<8 then pos 285 9 9 9 else pos 380 15 15 13
 if (shList w i j t (k%8=5)).all test then k/8 else 0
abbrev yR (j:ℕ) (h:hRegion (page j)=true:=by decide +kernel):hRegion (page j)=true:=h
set_option maxHeartbeats 400000000 in
abbrev rays (j:ℕ) (hj:j < 95):hRegion (page j)=true:=by
 interval_cases j<;>exact yR _
def shCode (i j:ℕ) (b:Bool):=
 if i=0∧j=4∧b=false then 51810 else
 if i=0∧j=4∧b=true then 56090 else
 if i=0∧j=5∧b=false then 51810 else
 if i=0∧j=5∧b=true then 56090 else
 if i=0∧j=6∧b=true then 867 else
 if i=1∧j=4∧b=true then 875 else
 if i=5∧j=6∧b=true then 873 else
 if i=5∧j=8∧b=true then 873 else
 if i=6∧j=6∧b=false then 875 else
 if i=6∧j=7∧b=true then 873 else
 if i=6∧j=8∧b=false then 875 else
 if i=7∧j=7∧b=false then 875 else
 if i=8∧j=9∧b=false then 874 else
 if i=8∧j=9∧b=true then 873 else
 if i=0 then 12 else 13
def shCase (i j:ℕ):=[false,true].all fun b=>
 if b && i==j then true else accept (shTest refTable i j) (shSeed i j b) (shCode i j b)
abbrev unitSh (i j:ℕ) (h:shCase i j=true:=by decide +kernel):shCase i j=true:=h
set_option maxHeartbeats 60000000 in
abbrev checkSh (i j:ℕ) (h:i≤ j) (a:4≤ j) (b:j < 12):shCase i j=true:=by
 interval_cases j<;>interval_cases i<;>exact unitSh _ _
end Packed.Four.Fr
end HalfOrder
namespace HalfOrder
namespace Packed.Four.Fr
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q0:Row 0:=⟨B 0 (LB 2 0x24bfff6d29594c1515e471b90dc83721ba9d706e437220e0318e885 (LB 1 0x24bfff9863b57db071aba9420700de401463981bfe470019ddc870003720fc62248a5d (LB 3 0x24bfff7b39cedaf8e8a374ea12a740b2739ce73c3569b8e739dd57e23d955 (B 0 (P 1 0x24c000a9df834eea838ee4001dc71c6815 0x24c000583862730371f6fff280003721b914e508defa0000dc86e43721b90dc8908e8710d07349b8d1a0000dc86e47b93039f000003721b90dc86e43722ea831e18ad) (LB 1 0x24c0007f40b1f735f65fff1c6815 (P 0 0x24bfff785d1376047dcefc6c509765773f2731d3815 0x24c0008e2c76d84e35d94f58c1f3815)))))) (LB 2 0x24c000a9b87e93c99f3801a5c151885 (BL 1 (LB 0 0x24bfff7474e28a007f6e0c901fe220e85d (LB 2 0x372013909611650fc8ea8db0da8002075 (LB 1 0x24bfffcbdfd9f4936a621a1e4815 (LB 3 0x24bfff8aa7dc83829c621a1e4815 (LB 0 0x24bfffe17467bc67ab63a224180d (BL 1 (LB 3 0x24bfff8d47b28547c8aca223681d (LB 0 0x24c00015e3a92a2998a64f01426181d (P 1 0x24bfffc1b556b5274a62cf5bd2ff81d 0x24bffff9e1db9a27d0fe4171425a81d))) 0x4980001c12812b1239208f08f3000222d)))))) 0x24bfffc68d354d67ed8c4bb791e63541db85d)),
L 0x24bfffaa419012b75660061729fd,
L 0x24bfff6ebb4edd48bababb8972babaeb8f1949fd,
L 0x1b9009a526d3eb744dbfff1ab9fd,
L 0x1b90096acf53d466665fff17a9fd,
L 0x4000179ec2c5,
L 0x4000179ec2c5,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x80094,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q1:Row 1:=⟨B 0 (B 1 (LB 2 0x24bfff777fd39accbbe470dc8725e962630dc86e437220e0318e85d (B 0 (BL 1 (LB 2 0x24bfff6ddc9bab9c46c57b96e5b9768c5bb0008262291db96e7726e5b96e5b96e5b96e5b9833fc3a0006e5b96e5b96e6d7d11108ad (BL 0 (LB 2 0x24bfff6e4b0503ba2321d44af721b93dc67eec07e5335df23ee5f05720dc9b93726e4dc9b93726e4fb306712000dc9b93726e4dcadeb511082d (LB 1 0x24a2995c33a5849864dedff3cdf159c706f0011db74700089ce470000000fc4111a82d (LB 3 0x24a29931fffe4a3a71c0fb106ad975401b20000000000016807470000000fc41117845 (BL 0 (P 1 0x24a29a5c40f688d0a07e471b901c0e9d81d6950943106e42136e104825 0x24a299254b80f001db7400f185bc139d71c4a0ca8c493e7b525ea8f5d034a23d88006e5b9c96a16dc006e5b97e83b6cad7d91068fd) 0x24a29988dc7a55be6237615cf1e66a510c81d)))) 0x24bfffb3182adec6d29e9d7ac1e66a510d815)) 0x24bffff0acf16b43e0dfeeb1196037e0f531f9a4d0f06f1c8378f1e3c720de3c78f1f44ac125955) (LB 3 0x24bfff81a57f44d86b9e73d6f5e66a510485d (P 1 0x24bfff8c39805ce069d73c78f1e682512e815 0x24bfffeae737836e3a61f9109815)))) (LB 3 0x24bfff6d6e716b2e476e5b96e623cf2f36e5f7de10285d (BL 0 (LB 1 0x24c000e4002fe35016c0b0dc87b1362218ee382ec37220c8a0f8815 (B 1 (B 1 (B 2 (LB 3 0x1b9009944c73b9666661f112e81d (BL 0 (BL 1 (LB 3 0x24c0007ff80200666661f1127825 (P 0 0x24a2992cb9d9070fe0e6f94f4a1e186de486656e41bc1f5dc81bad496e42f7f45a1100c4621b91c561b1b91db8f91b91fbdc51b91d94cc1b92e5a10fe95d 0x24a29946987c0aa4ae53142cbababaed89103825)) 0x24c0007fbbd290666661f112781d) 0x24bfff88af0527f229531273bababaed890ff81d)) (B 1 (BL 0 (LB 2 0x24bfff6f95d04aba484af726e5d11e1b96e5f7de0fa825 (P 0 0x24a29934437c360001c659c10e35ce88e47a56c0f00b6a8001b84e8389d2fa896f4305e224ff30001b91b91c82ec1b20461731baf264891b92e5a10fc8fd 0x24a29952aff8b71c3e5840f8b810baed89102825)) 0x24bfff8de2bfe2b8d554cb84f9e5baed890fe81d) (BL 0 (B 1 (B 2 (LB 3 0x24c0007ff9b947666661f112584d (P 0 0x24a2992cb1ad0708e84c4c754a73babe2cbabc73bbfbe7620dc9bac510badb75bafc30badd2ebbca110fd95d 0x24a2994dac3f92ab9fb57578f1e66a510284d)) (P 0 0x24a29930702d4f40046af6d60418d0c348f23be0627400789b3fdb28abccceb8be741eb0d046a34261c0000dc86e438880e622008436c3720f0bdce3642ec850fd95d 0x24a2993c2a150ada34a93b08ec9f27773f46d102825)) (B 2 (LB 3 0x24c0007ff9bb00666661f112784d (P 0 0x24a2992cb9d9070fb946404f450e6f94e4813a6e41bb79fdc81ba6656e42f7f45a1100cb461b91c50f01b91dbfdd89d1fefba1b91dbc6b1b92e5a10fe95d 0x24a2994a0fae12d6d954cee5bababaed8910384d)) (P 0 0x24a299246e4dc80014b8eb800bf470c251eb9d9070fb261ed9e484ad13a1cafb8cc30a99c1a4200ec011b92f7d8ca110001b91b91e61d4cc32e5a10fe95d 0x24a2994f3fac8371765842aacee5baed89103825))) 0x24bfff8fc73affd4f611ffcef1e66a50ff81d))) (B 1 (B 1 (B 2 (LB 3 0x1b9009944e4a02666661f112d825 (P 0 0x24bfff81f0ececc49849a394f1e3c78f1e3c7efec5b06f1e3c78f21ae792903c86b9f432d0f88fd 0x24bfff8fc7630f3a0ed03c78f1e66a50fc825)) (P 0 0x24c00125fdcece585b975925d725ee773f0fa0fa825 0x24bfff7ad03233f125d1341fbf085cb73f46d0fc825)) (B 2 (LB 3 0x1b9009944e2e72666661f112d825 (P 0 0x24c000ffaba484af734af8a1e1b96e5b96e5f7de0fa825 0x24bfff8f9bbc362c00568473bababaed890fd825)) (P 0 0x24c000e105946aba484af8afa9d11e1b96e5f7de0fa825 0x24bfff8f9d7a9d7a72583f3a8473baed890fd825))) (LB 2 0x24bfff6d14ac330002fe470dc81b906e41ec546c1b906e42136e0f881d (P 0 0x24bfff7ee415dc001cd3dc3b171f4ec8fb96078060954d936d2c13ac026782b0db50a6a8003726e4e4cac52402bed9ba159704dcadebd0f7845 0x24bfff93401f1dc356104db9d5e66a50fc81d)))) (LB 2 0x24bfff6ddcb18da2476e5b96e5f629f9f6e5f7de10380d (B 1 (BL 0 (B 2 (LB 3 0x24c0007c87b947666661f112981d (P 0 0x24a29925c88203900441ec1f4a73babc73babababbfa35460dc9bacbf4badd2ebaffa2badb7774ca110ff8fd 0x24a2993c2afb6f28151d6e7c9ddcee773f46d103825)) (BL 0 (LB 2 0x24a29929302d451e07b1e773bac8820390034a73bad4a2f4f716f4ecc467fa35460dc9badee7bbca110ff8fd (P 0 0x24a29ad51526c24bfdd28160a560702258130873e9d44c0dc821a520ff825 0x24a2994a8eb6f82840c18b9410b8ca827418dca0235107825)) 0x24a2994d6a1fc774a8c14c44aff907b73f46d10581d)) 0x24bfff8a6d4de2a2705310cbfb9ebaed8910180d) (BL 0 (B 3 (LB 3 0x24c00099ec64d7666661f112f81d (P 0 0x24a29adcffb8c7681b901b906e40720822181e037206e40dc821a520ff825 0x24a2993620039ec6bbbfc4b12bdcee773f46d105825)) (BL 0 (LB 2 0x24a299240dc80dc7fee31da06e406e40dc81c8208860780dc821a520ff825 (BL 0 (LB 2 0x24a299285115c977ef37ab9a56dff53af0f167f894e5b9736d42e0a2eaedde17b69b9134d8fb83b9e746d5ad0f510295d (P 1 0x24a29927772b01cf6547057596e01ec38f8a3e63ca7fa15eccfd474177bc673bc06acfbb0c02b2ca1110495d 0x24a29935422ec0c1bebb2b60018a5d5c84277a01e480ec5c67211b82bcf437244ec9732b786acfba1341e68d27d10395d)) 0x24a29956109ee36b5fc94fc11054a0f73f46d10a825)) 0x24a2993de5ac44b661f9342338cc4eb73f46d10781d)) 0x24bfff9dd4774d0dd8aaf8b2f1e66a510380d))))) 0x4980010087e88487607b87887d8002075))) (LB 2 0x24bfffcfc1f09e9d028cf123b73e6ac0e6885 (P 1 0x498001c00ab0ca09188a8a30b58002125 0x497fff4787207487487f07587c0002125)),
LB 3 0x1b9008e5e72caed8e739cf55b121885 (LB 0 0x24bfffc77e495b13994588c8f1ff578f1e3c7fbe6af06f1e3c78f1e3c78f1e3c7fd5f432c0f0a5d (BL 1 (P 3 0x1b900959a05fcef49931f80fa85d 0x24bfffefe546f5dfc7e93c78f1e63330e085d) 0x1b9009c8bb22439d865e7712885d)),
LB 3 0x1b90098eafa532da5211ff0ec885 (P 0 0x24c0000c8e55401bab89200b50245cee772dd5cb772cba73e5813006e773b9dcee77a9eb96e773b9dd5cb74d0f40e0a5d 0x24c00064a8f89412d501cf8dc0e4885),
L 0x1b90097511434e284661ff0e89fd,
L 0x1b9008b54802382336de3c78f1e63230f9885,
L 0x4000169440ed,
L 0x4000169440ed,
L 0x4000169a40ed,
L 0x4000169a40ed,
L 0x4000169ec0ed,
L 0x4000169fc0ed,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x80094,
L 0x80094,
L 0x80094,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q2:Row 2:=⟨B 0 (B 1 (LB 2 0x24bfff707fd5e3e2b0de3d56e5e037fba53c78fffe7792903c7fd9aa6740de3c7fd5f432c0e0955 (B 0 (B 1 (BL 2 (P 3 0x1b9008dd29c368666663e30e780d 0x24bfff8919d26ba2840067faf1e3c7fd5e3c7fbf47706f1e3c78f23677944cae949d845170d882d) 0x24bfff7eacc5a1ed36f38006f8ff9254f3686566056c81c9b91e110e9251db62f4006e5b9dc6f1f94006e5b9717ae6e6d9c30d88ad) (P 2 0x24bfffb644c96a0781f67e1f91b972fdd71f90ef815 0x24bfffdeb33c1bc9b52ebae70ee7a23d929f4e3a74a938e73d4f5650dd8ad)) (LB 3 0x24bfffe49dd5539d7109cf7550d7815 (P 1 0x24bfffa048a8d5e7af6ddf2aa7c90d8815 0x4980004086606986786b86506600020cd)))) (LB 2 0x24bfffa503f0469a6e69b047d6c6f8c0dce9000000000046dee870000000fe330c3955 (BL 0 (BL 1 (B 2 (LB 3 0x1b900909c7004c666663e30e380d (P 0 0x24bfffab1ffe581729c50ce42024cb2e5be2bdcb772bdd4778ea2006e773b9dcee7ae4bdcf66edb9e1ab374d2df0d982d 0x24c0010371bc8003e05b90001e390da80d)) (BL 0 (LB 2 0x24bfff6ebc73c7599081be2cf73cd9c0837748babacdc791bc9ecbf3bd141c775101babad64abbcbfb0d982d (P 1 0x24a29965f8ecc4622113cfabff23b16294b8d4d536c6eee78378f6dbf5a0de3ce0bc345170d5845 0x24a299269b8783226188aca9ec4f18f463754bcac3be2c015ac5edc48a8e00dcee9cbbed000373b9eac1046d2df0d9845)) 0x4980004406986b86586685c8578002195)) 0x24bfffc3c07c1db7830acf9bff229b9a74bff52e7ae9eacf8378f40c8900de3c78f1f45170ca8ad) 0x4980004405d05e86606985b0570002075))) (LB 2 0x24bfff6e69035ae386403010921bb278a136eab01ae19de391c2889eb96e43e6bd55a7045ff03e4789d1b91d5ffd4bfa2a1b91b91bb962a9d296920b6955 (BL 1 (B 0 (LB 2 0x24bfffab1c3eb94c33ba4c73bababaed880e2815 (P 1 0x24c000573718c520b880e48e5e390d6815 0x24c0000864dd157838f30538e44f0e0815)) (LB 2 0x24bfff7b54d20e1f7724006e5fc10da815 (BL 1 (LB 0 0x24c00023987946032feb3de95e75baef730cf80d (LB 2 0x24c00098330d6be379f3e30cd80d (BL 1 (LB 0 0x24a29927884d34e801c4d57e49c90250c581d (LB 2 0x24a299bacd154ad0ee5ef90da81d (P 1 0x24a299606867f6494e85e30d7825 0x24a29a6c3c51955a3060f90d7825))) 0x24a29a355ca34c9ccca3e30cd81d))) 0x24bfffb3a4704e73e1dd03e743c10da815))) 0x498001f585f86506586b06586f8002125)),
P 3 0x1b90095babf48c77e033e90cf885 0x90b42ea698daaeeabfb57a8b006ad24ff5e74d47db4f3dc930965113a1b91b9652f94e58c3fe830001b91b9211674baface6e41b91b91b91b91bbdec7ba2e78a0bf955,
LB 3 0x1b90090add49f4b9fed1cface0b3885 (B 0 (BL 1 (LB 3 0x1b900993f44169812663eb0b985d (P 0 0x1216854ade8070787afa487ef462ec02b20badee8648123d3b34067ff8efee3c41b93727059901e0196a4fa9b937799dd65792ede1dcae9d2206e4dcae0a70c182d 0x497fedc6a804eb2e604cdb96e5b96e5c151ea7e6e482b0469292cb939099acf66028ac5766e5b9aaf2d4f14dbf1b76e92bdcad9c30ba82d)) 0x1b9008aba81e935007a12b8b30bf85d) (BL 1 (LB 3 0x1b900933244292e4ef13ea0bc815 (P 0 0x497feda56a17e4f02fb4b7f41c4359c1b91b91bf0fb8bd6469085b6e489d789e13cb145676fbcbeb105a49d7a561de996c3dc3d2105131b952b1b92e7830c482d 0x24c0006bd9cc1daf482836c021ab0be815)) 0x1b9009af2941345d5b13ea0b385d)),
L 0x1b900a4f70dfeaff9006e4001e310c3885,
L 0x1b9008b6de030064588473babababaebf80bc885,
L 0x1b900a3fd413af666660690b6885,
L 0x1b90092f2d3aeea66660690b0885,
L 0x4000169540ed,
L 0x4000169540ed,
L 0x40001699c0ed,
L 0x40001699c0ed,
L 0x4000169dc0ed,
L 0x4000169e40ed,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q3:Row 3:=⟨B 0 (LB 2 0x47c98fc17ad5cbe3fc5105bababe57ca59d5f055eca09b6af5bd38fb33e5bc7121c77dde8e08cc3cc9e70a9acd (B 1 (BL 0 (LB 2 0x121685d4ae8070787b210afadd5ded35c27d6046e6e07154e2b009ef9ef9637429e4a0a1a3712882b1bc736cbf002f95810cfa0d29e6768cc8c30bf82d (P 1 0x485a03f17a78305d00c53e80dec8602d607d 0x242d06473d08f420f4b5e31382f607d)) 0x125b723fe20f737939385c85f05685905805a0002075) (LB 3 0x8f931e5e031583f96410b91b9a44c66f8ac8538429c2e8c26c930b0bd4a45300f6e5e17b9c19d1b9b2a2d130006e5b96fdd76e6d7a80b19a5 (P 0 0x8f931e5e0383c3ddd4eb80f853d46033b0ea1698d8f2203308adc72501fb93e542277a1a5c1b00800dc8755dfe05b66000dc9b937a2ecdcade8c0af9a5 0x47c98fc1846c876facadb3e9a25f980a98d5)))) (B 2 (LB 3 0x1b9008c3ba1f376b8211cf0b085d (BL 1 (LB 0 0x8f8ecfde1676c4eabb21bcc55c55c1b15d60878ae82e7e6d1b264fb17d4d621c876dd227cc9ca1b978445cc70474f130b2476fef2360a29a5 (LB 3 0xdda1726937eb0c818202b607d (BL 1 (P 0 0x242d05339db0e97e91e18cc002a20bd 0x242d76403d1d68dea24cd30702922d5) 0x125b6a9ca8ea4fde4c002b20bd))) 0x372485ccd8e0977b1b6cb00c2b737670be495725f9af4d638177afeb71bdf7f0b080d)) (B 3 (LB 1 0x497fedccd8e7bf155506b37db1d62f984b748741f68fea1aaf4653cff59b0b080d (B 0 (P 3 0x1cb60e30e87285f06186086305d85e8002195 0x92ffdbad9cf8f831207d) (BL 3 (LB 3 0x1b90093acffd65a69aece30bc80d (LB 0 0x497fedbf411a0e00550320a0c7041dbacc296efeed1036dc0a3eee331cc4cbaaa84f24e77ef382d1bad88dab3d00e8c211b952b1b91b9371e81767659830bb845 (BL 1 (LB 3 0x1b9009ae58cb520ac0d97fec70b981d (LB 0 0x497fedc214a4fb8ad79e29948cba28521b3c1becd8cfa62eef80f71430721ab863d640110121162f83e2836f3c8381151e4cc78aeed1a45b593f959857157beb8b670b895d (P 1 0x24c00125aa8f64a3ca15c80b6825 0x429bedade4b6d4272511a667205b5dfebeab00c0d1bf820d0030b984d))) 0x1b90098d2684fdf351e9e30bc81d))) 0x497fedc305c7a0dc81ba74e4e688df745eb8680a73e2165ac4166e21b1590baa0047a2f4e51d06e41b906e41b906e41b906e41b907cc5a4d77171cfa82a2bfcb3abf83e4b4f4b0be845))) (B 1 (BL 0 (B 1 (P 0 0x47c7687aac2765fde639595e0aa8d5 0x496da3731c58970505f11f691bc2e0e665e7877e78d4ea3f5e37297ebab1a35c4d9f0a5bfc46106e42ed6f30a7588ea80fdc765a80a9845) (P 3 0x166fd9bac6c8c8acaba3b0eb1e0749d099de9807add20a680d 0x24a29987281104472da25e0a280d)) 0x242d1ce35d66158e951c6cc3828a0c5) (P 3 0x496db9ecc8589de027a2df17cea65697e59d955e13764813abc4ed39f4fa3f77937890ee7c0c408a5671283933a627c3d96ebcce40c94f5b8b0ae82d 0x24a2996596dc55d1ddb1800ab815)))),
LB 3 0x1b9008dd35b6a2765751d60a4885 (LB 0 0x47c98fc194e22f703b01a12579ecd7847731e5babfe92a25395995ecafc8cebdf9bd17d1f4cdc79482e70a4acd (BL 1 (LB 3 0x1b9008fc74035ee82031cf0a7815 (LB 0 0x8f8ecfde3d394472016201411670d0c01aa0c4564e8d02acd326e4f17eb373bede73ce2e38f6141810f46eb3e3963764e7239bac20b40dcc941a09f9a5 (BL 1 (LB 3 0xec45e90eb9e9218c82029e0bd (LB 0 0x242d01f8bd78ecfe8dd7f4c0029a2d5 (P 1 0x90b4c9af743958b4a000f662f582f8243557d113dd47b72d3709a41b9246b03e47323831e84b901c2e89c81ba8fcb3549c11cb1bd1878cb1d368033e1dd5b5680a28fd 0x92db46e6274fab6e0852e67efa8fae8264667f4381a8dd6cce4a346e2b057dafd7c3d0ac4031cf4910e8278c691aff16623c00dc81e17bb506ab28a85e20372096328c81b9043897080dd70b4140a38fd))) 0x37696dacae9eb6a03fb6e0284e38449c5f03744307733b40c917e6d0b3940aa81d))) 0x1b9009732b1f1552f2e1cf0a785d)),
LB 3 0x1b90094a29e42ac324bb098b309e885 (B 0 (P 1 0x485a2cdbccf6fbf12c9ec90cc0f1b94a13087926b11b7a93284c00113b1c4315481b906e4709e046e38d69b85306e581e0dc7e47070164c5670005770e1c0719089d06e579f3f0a28ad 0x1b900a022dc913ca3d81cf0a485d) (BL 1 (P 3 0x37211424537188101132caf98c402b909181076e8c00371ff422e7dadbba0227ea0a480d 0x242d51a541ec04b1f7e6c785828a0c5) 0x372113e1703cbe6d0ff947be62fce7cbe568a123da6031e25243081803720227ea09e815)),
L 0x1b9008d419c577d0de1f3881449667b098885,
L 0x1b9008fe99d4da0b4efe04dc9e9a098885,
L 0x1b900a2a94616e98b4a0d2098885,
L 0x1b9008aadcfe95536773bc78f1e6577095885,
L 0x1b9009255545939d8660cb095885,
L 0x1b900938f8be063ec910d208d885,
L 0x1b900980e42f6e28d030d208d885,
L 0x1b900941411dcc4c1d80d2087885,
L 0x40001699c0ed,
L 0x40001699c0ed,
L 0x4000169e40ed,
L 0x4000169e40ed,
L 0x8083c,
L 0x8083c,
L 0x8083c,
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q4:Row 4:=⟨B 0 (B 2 (LB 3 0x1b9008c08416e65839fe7b8b409885d (BL 1 (BL 0 (P 3 0x1b9092b8846a767783cb09a0b09b815 0x242d01f8cac9a2dfe9ba01b1825607d) 0x23e4c797c317bf31b63b18252265) 0x3baa25b437f6d6af22b7e2570d7493bfb9f91c20395ec33d1508216b809880d)) (B 1 (BL 0 (LB 2 0x485a0c8f0cf6f27e560dc9b93c7458dc9b939ece936867da30a1252e305072812edd38d900dc9b93764e8ef210d7e25a340f9372dc723ade8c0a782d (P 1 0x121684c125534c2cd86027a07d 0x90b421baaa9a06f54acdc4cc151c71960bf58edbdcc4f77d87bdbc76e8b82f32276c1de400744b7bd079e97890e82104e813ddfe9a6e391cdcade8c0a382d)) 0x12168d5e331b6579ecd02760c5) (LB 3 0x12168a2350f4070674ab78badeff1b03c1e80824a3867646ff0e219b17ae03f88c98de7571df8c9fcbb72ea1e13e211746036ba5d06e43ea5ff1e70355d15057836c06ee2b96a5409c82d (P 0 0x242d06476658dcc4e8e6fb31826a0c5 0x242d155a26595df7f0af3a8b824e0c5)))) (B 2 (B 0 (LB 1 0x8537dbf870d8602560c5 (LB 3 0x429bede75c1fbbac6cc573a2a05531c81bed1db3ae383d4c5d748b22fa0d420f820dc5691612dc284eed7f2da6a8ec75211d113994d1bcd60909282d (BL 2 (P 0 0x10a286c5fc0f6f2ab31824a0bd 0x8513c1e860dcf823e0bd) 0x24bc5322b34752fcad7cb508d80d))) (B 3 (B 2 (LB 3 0x1b9093d10e037c2c53d1617077bd34eeaf09880d (P 1 0x6e422a25e1b02027a0bd 0x1b9093e105e07b4b8776e87075ff09eeaf09880d)) (P 1 0xdcc504133105a0fe74825607d 0xac52bf11e8831f52b114c73ccacabe401cff25fdb97b5452d75b5823cb8f835e7416b047f18c39b10e54a1314ac190d95a0ec7401d9fc8bfdbaf27632a501b90371fef5a41b1632e5bc9ba9279d8609b845)) (LB 1 0x125b7364b9eefd1d56b84684a04c04f04a84c80020cd (LB 3 0x3f28e104cc6f39ac2ff8cb1b6bf13f3159fa46e6b0224a70e0312faf0bdb35d09581d (BL 1 (LB 0 0x37248627b0cbf80aa21fefd058b6c2eeeddac3b76b0db2ff8463cc09e81d (P 3 0x1d6db9b000e4684a1a925e50309881d 0x3ada5f3c4b5597dc1417620e190b22f0ebe84e310b1977fe92e88839b96c8ff1214158e0af6275a6a381b295801b901c0410601b90207572a01b901d56e4603a1cd0a36c8d682dbaf3467582a6b09f809b8fd)) 0x7e51b9a4953b282620bd))))) (LB 1 0x485a46b23a01c19da71d4f8c2694905405784b85084f8528002075 (BL 3 (P 0 0x24a5fac6ba5f2f4db454d0252265 0xe219673d3d457fb1b0233df23c904b84e84c04e04f85100020cd) 0x90b407e3a46b684c85084684c04c05000020cd))),
LB 3 0x3720148a04b85184784d04284c0002355 (B 1 (B 0 (LB 3 0x1b9092e9bb48a25a3d832609b815 (BL 0 (P 1 0x121692c035654e54754682bdfc40debbace39f794b74a043ec09e1f4c8a800f2f12b29c971010d1f9329e11e7dce67b48e8f7f026e1aab57c5fa2d80b095683012f6628a7faa0ab09582d 0x1b90930cdba4f45aec39eda0b098815) 0x46a8076568ab7d22a7f66bcc31824e265)) (B 0 (LB 3 0x372485da2bc31a50fc9c30392e63403342fa196436688297c9b42180709880d (LB 1 0x125b9ecbdbea0bd2d6f823607d (P 0 0x20864467cb0f5ed00142d826235d 0x8513c385bf5012c9a91b95ff00afb68d0445e91fc95a5e6594edf1c15ac4a6822209dfd54b0c15598c8edca81a841b906ee9a8c50efbe48b0b8906e41b906e41ca4c20dac71f0c7b87095845))) (LB 3 0xdda16f6aa303e11c2d824a07d (P 1 0x125b78cf76ecd18ed6b84784a84a04c84804a0002195 0x8535ba7bea56b824a07d)))) (P 0 0x1b900991ba010586ec4b27a0a09b85d 0xdcc4ee4e6605ade9f484a84e04a84d8470490002075)),
B 3 (P 0 0x1b9009860d36e8487d8326092885 0x6e491061969ad84304884704c84584a0002125) (B 0 (BL 1 (LB 3 0x1b9092ee61c061f899144d08f815 (B 0 (P 1 0x1216e493b5652be074a2dbca722d81fba096962caccf7259c00dd1c3169d90d7b0e29ca04e9d2fa8554384458003a23d94d2c90d21b09582d 0x1bac22eae212c1d0a4a327095815) (P 1 0x242db4b2c1ead056ebb8c631824a07d 0x428e25acd109982107392d0188616651b8eda1d2fb7f648908f80d))) 0x1b9093557693231cf46a4c4ea0ee09285d) (BL 1 (LB 3 0xec45fe49b508c20774823e0c5 (P 0 0x242d041ffd00e0ceb645ad6b825607d 0x92db40b54f8d0a0d8861b4710d6d14d7ff3d7e9f0b86e98301c15a64bc67f4b3964c2a5802240e7dbf04fdbf2966cdd881453f7401b900a1262c0006e47c1b34e4401b900c3cb495720d01a6e9724e15c2a6ab02528f6570f5f1a508e82d)) 0xec45f476a123b0f7ad84304884584b84704c0002075)),
P 3 0x1b9009ca50109cd112e0d208f885 0xac52b7ab04546e9188b642422d1c94ab49f24f0983bde59a051b91bd18ba412b6e061eba945f61b93279a51b9207cfc1b921c9751b91cccf81b92e34d0878ad,
L 0x158a56dfd733821e365,
L 0x1b9009589757d552411a84dc9e9308d885,
L 0x1b9008cc236c09e6301ba0639746577089885,
P 3 0x2e5e2f85a9d9ddc764be4a80935cc3856fd386cc7fc07695dc92ff5c01e5b4bb3cbc9d7ed23aaa3c6fbdeb65a0bd85c83e4b12c4b2e2ca15bf92be43ec88a02dac65b32a67c68034750a1513972b05ff7cef173254113106 0x2e5e2f85a2dbe0992914ac8152db6b2713c6c63caf4277d89dcbedcd110bad8ca217a5831a0c047c5909476d5b9312df293985b478570db42f5cb1dfb670394acb3ec3b15d3d4cd59a91d899c898f23288bdd87b5a2f9d93175e55140d6d3a0221590a13ad13d8f0a6a0bac113106,
L 0x2e5e2f85a9eb8dbb41dee73561e5db634614eda7aabff4497ff34c46b5dc774b3f154aa833c8ac0658f341c9783808f39259934f6ea47f52aace41095070d3bf83c2c2d8fb0b49077429c3e06ef131325d044e8f6119202bcf5abbb7b091c1fd71415635cf2e28633ae26f664042d84e49e38d6fa660a8630d22e113006,
L 0x2e5e3e5c1b511712fd3a4d243458844ec5687262546359d90c508f2e2d21122487bdf8305635caf1488f4f31d94b76e5b96e5b96e6e7d0646d84ef60d8c2e5bae49fb369510c84aa20a96e493299e4a809a916705410b006,
L 0x2e5e3e5c1ac42255c6760f3ee04410b41625194ffca8d97723bbc227350462352faf61846bc166453961b48cb79276e5b96e5d3456f4c0a12d960987f2b6864e50d68cb69e4846eea534bbe6e5ffedd48a83980144103006,
L 0x1b9008ddab9eba8548c595a8e686d59f6a31929ff8d07b885,
BL 3 (P 0 0x3e80168fa59299c1bf 0x3e80168fa6929c41be) 0x2e5e3e5c060ac0f62d97f2b039879eb401684b096f2c0c5f2f242fe0c41c41f38c60808e4686f9ac402c477f1dbb0d807f62679f6b5f21095a4c9afefdbb7d2b926ba299c1179ae3c3ecef0055a7b8db58fc86af91d2d8fde6761063d46be20f1a1c7ce20ff006,
B 3 (LB 0 0x80b6c (LB 2 0x80adc (LB 0 0x80adc (P 2 0x80a6c 0x4000169d4035)))) (B 0 (BL 2 (B 0 (P 2 0x80a6c 0x3e80168fa6129c4207) (P 2 0x80a6c 0x3e80168fa6129bc207)) 0x3e80168fa5b29a41bf) (BL 2 (B 1 (P 0 0x3e80028fa6729c4207 0x4000169c4035) (P 0 0x3e80028fa6729c4207 0x4000169c4035)) 0x3e80168fa6929c4166)),
B 3 (B 0 (LB 3 0x8016c (LB 0 0x8016c (LB 2 0x8010c (LB 0 0x80174 (BL 1 (BL 2 (P 3 0x8012c 0x7d002d9e1b40f5) 0x7d002d9e1b40f5) 0x80174))))) (B 3 (LB 3 0x8016c (LB 0 0x8010c (LB 2 0x8010c (LB 1 0x4000161d4035 (LB 3 0x7d002d9e1d40f5 (P 0 0x8012c 0x7d002d9e5dc1c5)))))) (B 0 (LB 2 0x8010c (B 1 (BL 0 (BL 2 (P 3 0x8012c 0x7d002d9e1b40f5) 0x7d002d9e1b40f5) 0x7d002d9e1c4065) (B 3 (P 0 0x8012c 0x7d002d9e1c40f5) (P 0 0x8012c 0x4000161c4135)))) (BL 2 (BL 3 (BL 0 (BL 2 (P 3 0x8012c 0x7d002d9e5d41c5) 0x7d002d9e5d4185) 0x7d002d9e5dc20d) 0x7d002d9e5cc20d) 0x7d002d9e5cc13d)))) (B 0 (B 1 (BL 3 (B 0 (BL 3 (P 3 0x80174 0x3e80168f86125c4377) 0x3e80168f95d25ac277) (BL 3 (P 3 0x80174 0x3e80168f96121bc37f) 0x3e80168f85f25b4277)) 0x3e80168f85b25a408f) (B 0 (P 2 0x8010c 0x3e8016cf86325bc17f) (BL 2 (P 3 0x8010c 0x7d002d9e1a4065) 0x7d002d9e1a406d))) (BL 2 (B 1 (BL 0 (BL 3 (BL 3 (BL 0 (P 3 0x8012c 0x4000161b4135) 0x4000161c4135) 0x4000161ac035) 0x4000161ac035) 0x4000161c4035) (BL 0 (BL 3 (BL 3 (P 0 0x8012c 0x4000161c4135) 0x4000161b4035) 0x7d002d9e1ac065) 0x7d002d9e5c420d)) 0x7a13de5c4f86725b408e)),
LB 3 0x801cc (B 0 (BL 1 (LB 1 0x8016c (LB 0 0x8010c (LB 0 0x80174 (LB 3 0x80174 (LB 2 0x8012c (P 1 0x7d00469e1b40f5 0x8012c)))))) 0x8016c) (BL 1 (BL 1 (P 0 0x8010c 0x7d00469e5dc13d) 0x7d00469e1bc06d) 0x8016c)),
B 0 (LB 3 0x801cc (BL 1 (LB 3 0x8016c (P 0 0x8010c 0x7d00469e1a406d)) 0x8016c)) (P 3 0x801cc 0x7d00469e1bc055),
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q5:Row 5:=⟨B 0 (B 2 (LB 3 0x6eb74c93bfcb1024a2e5 (B 1 (P 0 0x125b680e0f1040d89d502260c5 0x47c701ea66c332b82f6b63fc0838d5) (P 0 0x3ba6b3de57c45ecb32a21043f803a7885aff0f1f6954b559f5b25f03c3212893740f81c5f329e07abfe3da7e524347840dc82bb2774fca00e35b63037206eb0d581b906e3fb8cd6f82fb7308d82d 0x429bee358d6ca99ff4ae014baf47a890dd2943987e0ed73521bfc4beaff208f80d))) (B 1 (B 0 (BL 2 (P 3 0x375833a456805b79ed9b522c5b5a94f14380a122f120371ff23807a5eb82022cbb09281d 0x1216bf6ea56443517502e5eb59db3fb01a01127cd644134ca2baa66eec6b743b33e00562d077a23224ab3532ae538906e3f1983d2460880ecc90b57c8cb678e116bc01b90828d3b39989f78f094845) 0x242d45cd46587e05f02e08b182420c5) (BL 2 (P 3 0x8537db82d0db1823607d 0x12170343132c6e62d6f823607d) 0x1216b30d032c83eb3b6822a07d)) (B 3 (BL 0 (P 3 0x3ba6b3d7583424a88d93db2067e9cca1ba4ac1d9533fb288dcaab2b1c82ec6e26344da1b92ef6a66e81b91b91b92e78a9fb20e2d341b91d88bd1b92e6c708f82d 0x125dfd80e0cf0c912b1823e07d) 0x125fb6816a9f3d49331822a07d) (P 0 0x125dfd80e0cf26682b1822e0c5 0x24bc5319b39ff3300ee6ce199083815)))) (B 2 (B 3 (LB 0 0x76251ce43ac2d823e0c5 (BL 2 (P 3 0xb7f4b4e729d4908f9291c59a3cd6a7527212af738c011cf23eae1110e711fed9c6a13ab39e3d21b0fd1f390d1cb0290154301b90b82445e01b904c0fbb8542f06e3fe5c5bb608507d807e1904bb4f087845 0x3b118c1d0728e3975679cdd95eea59239f6ff8af465fe26f577f8d2bae7908981d) 0x7d070fc3d0d6b84584884204484284480020cd)) (LB 1 0x125b6bc182f12cfa48f03e84504284904184700020cd (LB 0 0x8535b75692d6b823e07d (LB 3 0x92db5dc736b010428460410438418440002195 (LB 1 0x7e51beecde56b845848843847844046000222d (LB 0 0x214da87c3e51a4379d10b54ae0e708780d (BL 3 (P 0 0x1f94a94869479e02e29f97a0308581d 0xc5d5c63043633a04cfe388a9ba41205b729da6ef083e41309423083825) 0x496dec872352588236ceccccffb7f09b03884d3b5c9f56209aeafe021eeb084825))))))) (B 1 (P 0 0x121685d4d0f6ded956f84404684204404204300020cd 0x125b6bc182ee62133b284804a84204504584780020cd) (BL 3 (LB 0 0x497edae75595b281c92169d11fdb9ad79adf971af4da725bb2d6b27acd61a8ec4ec47f24be4bd4a16f162ef6f4967c0c99b59675d3a2887be308482d (BL 3 (P 3 0x103e9de33820580f8206385 0x92db877faebdd845848842846843847000222d) 0x4978a6b68420460420450458478002195)) 0x4978a6b684204783d84484204780020cd))),
B 3 (P 0 0x1b9092cc94c014ad40316d08d885 0x86c73562e37046d04484983f04503f8430002125) (BL 1 (P 0 0x72bb4a8da5eba4d1c724f103f84504004503d8430002075 0x125b6abf1d0925f0c8f03e84504184783f0448002075) 0x30d94b88b509694d104484f84184e03f04b8002075),
B 3 (LB 0 0x372115b26bc0f4c04b0f23f64580f97abd34fe55539040371ffb16e99f2c9d80231e5089815 (BL 3 (LB 3 0xac5285df5a03eebf2a876c8a6c80440d31b54563c4408980d (P 0 0x1b924c6204554ed8d03166083815 0x6e62935d6fbb862f477dc1516f13905a0f8b3d385da041da0371ff67f55f24d2086e3fa07d80d)) 0x15a5fe7685add0c7fdc860fed1aa4efcee334f12192c65848adcc1834695255a3ff8ba87d2c907d80d)) (BL 0 (BL 1 (P 3 0x1d894fd48e188af8b4a327081815 0xe2194c529d59afaf2dd22397ad503d04283f84503e84300020cd) 0x3b128fbf34cd6c952eb3df66893879705441a5c8371fd90b430306021d39087815) 0x125b6a12d9081250c8f03c04203e84503f0448002125),
B 3 (P 0 0x1b90090183b16295c2e16d08585d 0x1b90931a68c4c91ebf16b74d008785d) (P 0 0x372115ea8aafce8516063042e4006e46fd399c41306f8ac6f1c83af7a301b90dfc076355cc2c3b5815a14ac1b906e42dd2061b630e23bb406e41b906e41b90dc7e6547f4664d50878ad 0xad29d6d5bdb066109d82103095a46641e9906eac4945174b63f51f4f5ff4f0f85818776e857376f90affdcba055ee00878ad),
B 3 (P 0 0x1b900915dce38cff98a16d08385d 0xac528f4b0d2cb4bd644bb95ae205a43086ac1b90aabfb195340856deb2d85a3263b6129f0974b41b906e41b906e452b06e41b90dc7e6395d8eaeba701b9077b7c706e42ef540818ad) (BL 0 (P 1 0x5a92079e05907a134cefcdb704f2c16828680643ef8a25575ee220b08272ec02266adb9ad105df94cbf5f1b1aaf73ceab9a798af37e47d84330b9e1decd2183a5e784d25d6e5b93a53ed2fde9d6965e6f21d5dd4f4e95e5b7c69d92ed0ef3261c14b72d99735c3e4ed52e4ea4b6f0480edba33a8113006 0x5a91cda84c8f31562ca01a8af727c086d8de4bdbe1716ff3a95136b9ced4fea393de99f303c8678c936e39dbc5ab19a08faa079568526cd3ca333ce28ae40032c6c2cdfc6dce70e7cdf45a26e0f295e2d81cdc131688113006) 0x376972cfb00bc208f94dbba76d6c967fd9509a0c610101bc39a3e4b7f31430da0dd50a57ea86f049aade844ffdbc31656b11cebc77e3aca7e38664c7641c2f589f0aaacea4ecd07f8ad),
LB 3 0x2e5e2fb53a2fe1389737c59f92c1646e953ddf8aaaf983a2ec62b39acb86103cb75e3577f9cdec186fbfaa32ddfad2f2b59773175d13e3edacf0369d9610588a8ba5daa3acf823f7f962a2ac1a5fa10a699f68fae2e6bf2cedd9a9e0e10b006 (P 0 0x2e5e3e5c15af4f1608eff93c90620951fad54985042adc4d6b51ddf5bea7af70dfcc6b8f482beb0a6dad865b2d96cb65cb853eb86dfe9cf379e33e3035eccff0c24db072e5f0e474f04640b8980107006 0x1c4f43022440416366752439af26016c3338b569996fc583b132ac34b2423d29b01c4edac5534e3f71cca2eafc9d144045a50a224b8a3f20768cfec537d846c4607695f37cbe0d297c0dd151a0fe3a30817c56d3bc52c7f3380d000d8cfff26f75f19436072ce18103006),
LB 0 0x2e5e3c8136e78fc0fc5b6d1d900fe9359c10c3504f173acd2f8fafd5db9a1f73a38a9a29b380b8a4b5d809cdfe5c808d1f4dc5dddd97c2d7831b921bc6b8ecb795360f3f32677861befe23ab52edc4c8f23914cac52495a2a00890243eaa05d0a31b8876103006 (LB 1 0x8d80e9227c8e73e4a56a77449261cbd1bddd921ad5ff9fb7bac951b62369b6e17004d1203a6412f1b77ddd368d9bdf4cedf847a3ca2457bc971145e674db272493b4ae04ab57bbc100981ffd758e48a786b90d6ff8b4868499e4d7cc1a9f058ca48e113006 (BL 2 (P 3 0x1c4f42f6ecd7c33c4c0e172b9a7232cb279485bd190b0aba8553d677b0a07ef11490cb247ad18f679c07b231c2803879c1aa9ec9700d94ac01f5a483796844e89c93d1e946a6873a145dd71fae721542b5c45fed5c80b86eb1adb0edda7a854cc18d8b02b18a587624928ab5fe73a8ad7f30db0c3309741d9356ce8d30cc0ff106 0x1c4f42f6ecd7c33c519fc2d945afd0634b808be2f146327c678405e88672b82f99a9945195543d86bd42c90ac9134dc196e088c1e788d9ca40b9761b70e5ee05d7ab050731bf8f8028221763700e12f5572beb618deb67a8f95d8c40bb9ad9ac0ff106) 0x1c4f42f6ecd7c33d93b0e5a6b3e92db13502453ffc3efd4a0bcda7c8e74a842a63f7fc1871f33dec8139cecdec86de54695536c1e87f6166bdf1a15f285f25ffa2cb23858342e639de4d5a55af85460145989d03f99ebd04ff54c8b32d2d15ac0ff106)),
P 3 0x2e5e3e5c237d423566a9ddb432bbab364d6713d7a84efd9139b5dcdfc10226338716a6a469e91bbbe69b5970b79276e5b96e5b96e749368cad8f36c4fab8859c50319b462b96a45311dbbe97b2554eb064fa5f0344103006 0xb978ea9a0fbff2f249d8fa7546672b2f4fe66244800e96a15fdedf59385bbe4f6da8547068262c7685d73266f0b69790e52241db6e56b149ae14a02e009e9a4e6fb65981f73f50346739a47af23eae8e4ae3dc60d69e1459c10c812ffe7fa291ab1c86ce8dd74571027b5aca3d6a7d85d1d5a802d9a8850826d8c55fdda9daf5c7495946206ce3f29abf4dd98a54bd7b59d4545960f873045301a619b261d6b64c23a2e4acbfc88eb188726ab3083259b8fce34ec969b4a824df8afe6924be671c6437f853167763ae10702e,
LB 3 0x5a9193c169f458dbdb07ba604c4bad31ef7720360aa81a7c69e05aedc8621c714b59cecea40e64595301c068a92856dde71de8df2d6c28755a9576363b1c727939e2df5978f55faa6506498dbde7695395dd39bced7f63ecb8f184f1106b8b276f95bb14d4103006 (P 0 0x5a914e307002936f70774a7b1e45e1a8d549b134048767b8d84500aed8d024f84d5f8e0de2b2f0bc45a6b42e72ed742b0336af1216acb4dd76b1105cf6b5f08a816f072a4e508bf72b5d9fc90a9dbb15a164dbbef7a6947f9ffbb442fa5edccd935870ab60a1ccf701836428148365d6a0ffc156107106 0x5a914e306ff32a6ec4d194a9a2150a55e7db11513ba57c1f4610ea7d678b752b6aeabff02aa8c7567389d017fedb54f8b6fee4508fe8485079adebc1e2d094f70bf87e4fddfb3162310067a7a1afc948c42b087e880a6973927a8ab0f09551db6da19ed6418603cbcbbf9638e107106),
BL 3 (BL 0 (BL 3 (P 3 0x3e80140fa53296c166 0x3e80118fa4d2954166) 0x3e80118fa4d2954166) 0x2e5e3e5c141896b06412824e9077d90dacee7e0b7aa9e2b73401d18381189d7ffa2583c51decdefc707a143a3f9d8dd5e3b164639cce5bd310cdc9600b745e4b296ff1682f1250499405445ba6ed6700494537b944103006) 0x5a9193bdb452e361b8dc0674c68ab55063c2fb1f9b195b82d3b7cdfdb49787a75dc66bc887b216b1223266e20398738cb5ab1c1f690b3fdbc6e8838978d07a8047dc1907e0e8d92cdb0ad8d6c581f80035caeb418a8e4066b41623af469abd8156f9fa5b06e9acab68dc88fff35988d3fa2441ad7bbc744e4566c8ae73e1c5e2a87e6a13f92c436b5a0175ce575231029fd410302e,
BL 3 (BL 0 (BL 3 (P 3 0x7a1434498f853216c166 0x7a13d6870f84d2154166) 0x7a13d6870f949254408e) 0x7a13d68c0f85721741be) 0x5a914e306ffb79475b87d11868fe0807d89e0b2e0f63cb0542c3e5e98f95964a3bc288ef3651adde469d8b6b23e930664f1b2f1efa118066e4dcb1f344ed444c537491244fba18a39ce6ee884a932aff57e6d41711279ba01f82824051a103006,
BL 3 (BL 0 (P 3 0x7a13de5c4f86521b41bf 0x7a13d68c0f955258408f) 0x7a13de5c4f86725b418e) 0x7a13d68c0f95925841d6,
BL 3 (B 3 (LB 0 0x7a142c770f85f25b408f (BL 0 (P 3 0x7a164f68cf86525b4276 0x42ab80e385f25ac17e) 0x7a13de5c4f86725ac08e)) (P 0 0x42ac9ce385925a408e 0x42ab80e385d25ac08e)) 0x42ab80e3857258c1d6,
B 0 (B 3 (P 3 0x7d00469e1a4055 0x7a164f68cf86521b4167) (BL 1 (P 3 0x7a164f68cf85d25a417f 0x42ac9ce385925a417e) 0x7a164f68cf85f25b408f)) (LB 3 0xf42c9ed19e5ac14d (B 1 (P 3 0x7a164f68cf863259c08e 0x7a164f68cf85f25ac08e) (P 0 0x7a164f68cf86525ac08e 0xf42c9ed19e59c115))),
LB 3 0x7d00469e5ac14d (B 0 (P 2 0xf42c9ed19e17c055 0x7a164f68cf857258418f) (BL 1 (LB 3 0xf42c9ed19e59413d (P 0 0x7a164f68cf85d259c17e 0x7a164f68cf85f259c17e)) 0x7d00469e59413d)),
P 3 0x801cc 0x7d00469e5b414d,
LB 3 0x801cc (LB 1 0x7d00469e5b4115 (LB 0 0x8016c (B 0 (P 1 0x4000165bc0b5 0x8010c) (LB 1 0x4000165c4055 (LB 0 0x80174 (P 1 0x4000165cc055 0x80174)))))),
L 0x80094,
L 0x80094,
L 0x80094,
L 0x80094,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q6:Row 6:=⟨BL 0 (B 2 (B 3 (P 0 0xad29ff35b4780e40f88019bb071f714ca37876aa593a6ed0dac2d31b028a74e22d81e6e4dd96daeced54ca9685e4e8dc9bca96c3dc66ba2908b8ad 0x3e84933fcb7fcccadc7296bf683881b91deafca5bd139181e7b394b77680532dcf40ef6a94389b93d8f580c1763726e4dc9b937656bd8135220898ad) (BL 1 (P 0 0x497eda3b1195c055e1c477c656577fbbbb132384c01ba1ce263dcc3fd47b3989d1e5d4c449abb685f0eb38008eaeccb31a807654608182d 0x24bfa830e6eff47727e6fc078815) 0x10a6b690eba4fbbbfd501ee0c5)) (B 1 (P 0 0x485a03f17a0b723d2c7b9ecd0b3d502160c5 0x242d01f8bd0a916ebc319c9301fe0c5) (B 3 (P 0 0x24b6d02d53d6c6fbf7476ed5021607d 0x125b6816a9eb92ddc9301f607d) (BL 0 (P 1 0x92efeca9d1493020607d 0x92efecf756493020e07d) 0x24bc5308895a96812136fc079815)))) 0x242d121f1d38dd4ee621348f03984083f04503c0418002125,
B 3 (B 0 (LB 3 0x374660e26d45e375f77f8a036812d43b1d8e7dcfd160a87d1d079439916872f0b465c72febd04e87c21a1bfbcde5fc6147977413bbcd2974ba41bb2842d2bd48b3c58602d4306b5775ca91eecb578aba506e0c99da7fc3a9554f6573c894f23b924b3f7ddc713d214284c17ecddc1dfc8354775811a19c54cb81541852c4a19701153bddfd4fe6a9707a7d0c3ed0c9db5e34ce4e51810b02e (P 0 0x1c4cfb748395059558c4b99711981e89d6e03efe165270799f02027826d6f5e8f6f8f23400de301a59ec40821b0008e3a28d8be789fe95d2ba574ae95e6538fe73bf8efb281492d9e376f0a065267478fac789cbdfe65e5557c71c7c191e3f4411b006 0x37466105cd801297fb7dbeb8517feeaaeddf803317775c15a79ea2807087cd545b6e37b01b07b2f8581958dfbbe12c0cc68e38c8f6780120ae8b48291947f59bea9286ba2d3ddbe4bf92c0d54b9b59c283c9a72b52209335d8f6976184dc07c3dc20c413e648ff6fc125006)) (BL 3 (P 3 0x2b4bdca049da2fecd04184a04084903f84880020cd 0xb89fab236a7452b24f9e2d773c95bebc0fb8b4766e3c6d3153f134d07b80d) 0xb8a016cde3a1906460509fa796837be55066713b1dd53916d659b8c2cff9775d3f16e7d4fc95d44e7be60934f6488162389c94426c051e290778ad)) (BL 0 (B 1 (LB 3 0x7b5bde8dd3fd01b98f93fe2227e9e61082d089d01d0cd6bd4a8acf3fb230381f99601ba0e8c076072fa60f29d4049ea227401b901b90213eecefdd2e1e1673b0e7501b901b901b90371fe63052f60919d0859a5 (P 0 0x125b685b91f4d384c93020607d 0x496da3731749581d3b52ce412c882bc77302cbff6f4cbf162c3f65bbabac57132c1a22cbababac22f2e537e07982d)) (BL 0 (B 2 (BL 3 (P 0 0x1c4cfb734fab9e9a078fe31b1e713ec292919f8312a938c0accf7d0d2d7445257a38c84063b7f463260437f5f52df73b9fb14db52c9a78322b8dcff16215a918d346e47226b5db7c3eb8de53e9022d95b4125006 0x5a973cb1d4c4e15e84ef67e39b028b7f898ae89b16ed62637697b7f8b33b41c3682a005bc3f10d1375e6f40de48f0476e5b96e5b96e76d95ad048b01fe42115ab71b24456de079b067281a1f73738098672c16ea897c11b006) 0x5a973cb1d4b304864447a280b5bc46b4594841ad8f1e7d0552762317f1ca56cdea1ebcb33a08f51e5f6bf0c9c83e166b7aff9d272afe0f52b52b52b52b52b5d496fcad53033deec503fb3cff005d2dbbca08ddb0d2084a1b410160aad81858a47d4c09d10c11f006) (B 1 (BL 0 (P 2 0x10d40db4797df79383671b43c96e740bac6d96a8308181d 0x5a97b09d175dd2d88bfcfbebd4990eb40e6f96ab7b996729eb45375fe570a30234ef74a2fa0b7e85d7f34bb3df00f1864e82f5ecacb7b5485ed951899046eabffc28d155a018f2b726a3332d48cd6bebd7568be4be38d4ce4ff58e2814411f006) 0x1d6db92d9c6e8e9dd9116608980d) (BL 3 (P 0 0x5a9193b293971600621324ce1ef50f3de7f9cb4085ded8fdd5cf4304b38d24a66b5560a34be38601015f8a009c06444a79abfc978a6b33bb44d16c1d373493afd30fee60b3426b33b5ef729d2b9b411b006 0x35d9be5a4f1e916566b91166089a15) 0x5a91cda84c89cf7810223af20a10f1b97081e6eca41a07a422f113edd1bba6a51755eb9d6fc6c2716a8d706b9c8fe0f96d7192bfb9d677e3271d9894b6790de274ff7a6c932d2c98dbbeca922c88eece34a7ecae457c11b006))) 0x3d0d862addf0694cc99cdbd716432d0879ad)) 0x242d01f8bdd9d3418dc57c8f03c04203984083a03f8002075),
B 3 (B 0 (BL 3 (LB 3 0x5a97b09d175ab0c175074a7a70041afe907f03aeeb6168bec4f5ab8f5b30ed521a9c30623493b53e6a64c7138c96b1cef2f03a78c9b92d6edb3b389e288620c82c123a1dfdd4a6e83a35bcee6221c10b006 (BL 0 (P 1 0x1c4d904d0351da9da9f8e5e201dae913c3b9d3099987dd941b1042f534d9a494f16fcb5a2368761ba10eaa0cd8b4aa8651c7a5a5c1e82b6fb3761fbe064520e4fc702d02800b79c8bd6f7f960015b152425663386f0673b5c120bf2d4ebcfcae10f006 0x5a9193c16a00d42bc0ec942f166b14f9fe831defdf109cfa40cb967243dcf9d1d0450a4b153ef93d6eb84641af846f079cce5b70485baaf7b053e016100e6e090ff042cf06f4720f9f00a8a586fd758b1960925d88d8117006) 0x35e733aa5585dceb231d84140838d5)) 0x6c37efc652e0042cef592374ea57401b91b91b937e107e6ec0f1b91b93723726e46e3e471b91f37671b91b91b91b9202dc6efb6e41b91b91ba2f352b2e7bb081aed) (P 3 0x2e2805b37f98e7c2403f04683f04803e8498002075 0xc363b54e23b95b5688234691b91b91b91b91be12687d90d13a20d31f507f25e49e836e41bfffbcca1b91b91b91bd50dca9ccb9d71c226e88d70e875b30798ad)) (BL 0 (B 1 (B 3 (P 0 0x16899fcfff8598447295bfc8cd066e4e554764afca555493726e4dd42ff0d61d63edd3d57cfcf9d872ce9d65402f06e554a67199728734f6ed807f9a5 0x3f28f22fb99620f75e6eb2f13c1351a2f3ce45e7b496e5b976acec2a9cd2d6ae05b96e5b96e5b9dc706b22ec20588a2d7fe65d5ec08382d) (P 0 0x242d075add9712810fcd5c93020207d 0x12168aacfee1e07ec58020e07d)) (P 0 0x735e432539dd05a6ac71ea49b93764e8dc9b9a58278501d73726e54668068d815139b93726e4dc9c849e6e4dd40f3726e4dc9b96e391cdcae0d0089aed 0x3f28f30fab9c6351a57c6bd43ce71b91bc567275feb483c0f1f8d891e9e581c3f14f7455a2833e21b91c2951372371e471b91ec5ba2b021bd6f798ef6b408182d)) 0x12169122bf635866b0103783e83984083a03f8002075),
B 3 (LB 0 0x16a464efe3c5909c281efb0d96d4bb076f47555ba3e34d0370b00ee89b2e68eece99b22c21189249860140f488a4ccee4fa805c5433016f98d771fc1a2da1d67364bbeeb18ad5acc3df8da799c23497f7a6bbcc78214675a3bab276a876555421e31a993cc71b3f50602c015ac7a8133ade68d5813f47ecc8370c758452ab0d0fee5fad0203fc95d6989ea4dffb5082ad7592db7ce925a361c0923f18b21dff487d20e352df07e41dfbc827bf0f40b3bed3b45cc10b02e (P 3 0x3746608590ad28aa2108ef58784fe5d2161913a14b220327e1f08bb648b5dc070fdae9a5be72756a5e01877fb6d6c0fdb780ffdf23e94716dbf500bf67737abafebe2cfad7c43ddcf131be5af1196cf00ff4e8bb672cb491b4340ecea5b1a31e8e10f006 0x35e733aa1fc064be83f8afbbbfb2db0839ad)) (B 0 (P 0 0x379d84c3cf101847c4e73ca238f2642bb00d0556620360ce324d6f5f4feb44910f0b8ac5cfa51e57a793012ef5800a154429502115ba403583b735af13dbd6a21b1327afe83ed70235576fc8f73ba5505a975f623b04d472e12c304b71fe68b690b7deb46cffc0ffc51e59380f7d6cf066ead06b34b89a38f4cfa1a6f6a2f34468d657f1a2a94107106 0x379d84c3cf101847c5ca7ccb0e74731e38083cf01af46dd0d968a9053fe2b1b1da7f7cc414f21c01c38c8bad8402bb798a23c62018c86b4c518d6b69cd686de9a441f75893edc5040c9d9ad82afb0ccd7fa42678a6766cc39e4107106) (P 1 0xc36400abe5423d02470294f81566ca7fe88616232dfd87ec3ad8e485708c307d80d 0x152408196a764dc8a9215d510ee4186221389e86b405f207f9ad)),
B 0 (B 3 (LB 3 0x5a91882628e3d310c6a096bb5c4f2b4b9fc995f6b699289b930302576e69ae8dfa0992582c03409a2ee0023433bde7158e77d4c3ca36f20d7bab749e0e9564435d5379efd5a58eb5db6bfbcfeb26e5a91998583cfbe410f006 (P 0 0x7a12730f0fa1d28a4166 0x5a95ef77de267a81c391294d98fac648212da42b5270beaae0ff101b13a160ea73d56815db6c4b947af49d9571c65b138ba460349a02249e6e279d00ab1bcf8a0e5c1be690d1f3738fa07c9fc1a84bccaf7ba05d46bce29ac8c2d7523d465b0c8b87ea8658125006)) (B 1 (B 0 (BL 3 (LB 3 0x5a9193c169f2c83c8fb70fe134302da4e7a187c10b473d1d46e8f4f7b336c6837ce759d6c2202274e20a3cd784f1bb619f557f5db76419673b765ca8e4f329594acc0f312e56dce3cafe4effd07a334d90b6970d077dae72267797b03ed78706ee5d016806eaeba2f45888830117006 (LB 0 0xe5b2e210f3e0f1e81661dfc28b09d3e2e7d82d3ae79ea99431bb889b0b4ae82b036e8742f6 (P 2 0x317624ed1f573fd3530e4c219da207b8415d3c839aed32b501b94b2dce493833dbd69092cdc3fd28fb316189e7571764b8392d9a114000a9857819c5be48d8bad08e4c1e36d1bfb5b54d00f19d416eebf2a5456148cfe415a431a85f61a82edd41748e5812b006 0x396bf94cfbf8b6ea763fcfe7eb8e199b2104568356340f8a8e2fde03d9547e00de7b0dda035e87c2fe))) 0xc5d8ab71678ad3cdba1acff9d7cdb9d4eca73caa72fbd96dde2ec35efca9081039863003bdef02ab4dd2e3297797092a74ec36b194d8c4c9d3e0c37fd4ee19f1a6647f48cfe80b0dedfc25a07259b1331ee2f871e4d6d5a929fde695d90325d1e83cc58af4f97146141d7dd2daa7a11ae2e6d43830e3b6333de210b954e1155d893a312bb0b975c059fdfb8315c307c51fdb4a97fe37c9668b8c3058b50fb2d342bfa662f1b0df9ba4cbbceb9ef69db2e38b013102e) (P 1 0x1e2e1ad37e2472a11f95d9d96d079aac1ade6e9c627f684e99fed6e32c79ab0b2a34a5ac9d146542841bb6fc302515b96bc3e358cd6547c6aa78079854a2bc1e557efe53354c5dc8b58f92d1e59c6084fb1216ea26c393be8a5628e525f0efc73e37a525c979a39ee37cc6574ec5bdc214741bbf147e811b006 0x1d6db8abb40ad9f62bb614081815)) (LB 0 0x5a95ef84d9d8110b7b4c2492c8746d5a6d7f58e88576c08bebba9fdd1092fe825b9cd792a59707f5a204bb0cefbc2f48182df241a4c1f7c3b7fd83cd6b977bc3ec9b016f8d0bd144a58bc9ad71f72c6acccf3e5350c8137006 (P 2 0x3175803a29457cc5db89ae082a05e4d498e8266fe4f74df1234e1fde670632abc821409c37d32f4fc08d61b2d4105a59b4801b4e00fe702c0b7f4758c6fa190c83c136141ca18ef21c7c074f645b9e327d8726ef8328ad93c0b681fb5688cec7e597892b14a4de922410220125006 0x60bfc657c4b2accba558373dc71c4933d406f0107f95594d1d967effb01901185e177c3353e9b0575cd7864dbf8105a538418640d0fd240a6ec2f39906d31b409f1265f529506c43a7def02d564c99bdec13fb37d0c812b006)))) (B 0 (LB 3 0x37465f9f9f32f611c747a546683d7e375f3e47139d707da12282b212d63e3927218b802ed328c19eecbd1af2c074d5454c4a446b6b14f9cabd0b6033046624ea0122d418d6a76eee24a20247605742e2bb603c35082a9b9a64a84acaef2c7eef42faf636318b1ea5810f006 (LB 1 0xb89fb5e7aaa6d17f9b9ddcdc374c21d21d9a8258d01d40799f4c3727d808380d (P 2 0x60adaa38944f40318b6281adb340cf624f37c10608fb46c8cb315c28d0a610bda4c6f9232dfad56678089de6277e710f83ec669b86345898c57eac111be615d42a6ad2b3ffaefedba4c21cba16fb59a386cfd40fa4c8107006 0x1e2e1b1404b3e73c305d49952b7bb965856c27aa252811d41651e9a042926acf439ff57b4fd9fbe008200e4ee119a9c527cf8c5458b90a92fda0664af133db2a3922476a218e7f8feaebef24f1affbecef1df615adb55328fd1e7a79e83568f291345d96b92a57f8303bddeff68a20107006))) (P 3 0x115744427a484e1fc8c3e4b55083414a7af650be92baceda7b016a1c136ea2c30765f97ba74095c690b3cad4f80e2eb97c5aed2a8cd862341216041b84f8fbbb7f175c348e7d0dc0fe0b1978df346c574b591d1faabe0eda128a3919cd7ae5cac97dc900f7006 0x13145f4fc0d5a6c7351fcebb7ac60035a10469310831967e970e8abcd9e9d807b815)),
B 0 (B 3 (BL 3 (P 3 0x2e5e3aa672663a42ad1bd567c876927d059c191e1dc714f7d351aee998594fa78e68c1c6f502fdff46c453129c5e1644e89c58727f7b2e5c44bea3e578e68b31ccce9cf00e62176b677be41556f3a1a9b021c7c7822d0faf3c27b0e825a498504c5cbdb291bfe1441980a8e113006 0x5a931dde38237486d7f71551b7aa7bf4827c07e2a185a85504117059f0790202b80b2321069583b954b4f7256164c2d56d3d191029b9435174dcab15c973255be85043a669f1bfceec614c3bdcd7feff91bc2de0552311f48f3e92021fe117006) 0x5a931dde381bed7bfbfbfe3ae26824da66af81f337ce29d677ac5cde2c3515d281337362c9140192e6ecb7d95a0df642c0d3a5981dde46a840eda455b6acc20abca8d6163f44af09c5bbbfab5b385ef6852e204773af17d4399852487116e48a356bbfaa66125006) (P 1 0x5a95ef77de2abc2cfedb50b98b80d7c3c13d0626bc8d081ed3840d1096ba0a8e67862ab639a4d5537f2b0820046e0d5760ba68632ed8ec4993cc3ea1fb7bba66fd23e606922b80bcdbe15a53fa70e12b006 0x5a91882628e37badd7d87070f6eebb981a390ef85e2f4cb6700004e480782ef11755ab92c154062ecaf62b01acb033e32b33f3cf48f4c447e085a7b75b1dc6878c363f0a6dd517a96cc29fefa46312c60900f628d8ddb4baeda06fb0e9e11f006)) (B 1 (P 2 0x1c4d686b1211bb85837d6a371a0af19b2f1af365b3c30780bb38bcd3b3f69173f7cc5f18c39c77eb301eef9711e6ceba115d6610c090eba151bb2ff5bfdab5b5b8686863c59be4b05cf3e3fea268fe1124866c9ea1844a2841e38947d1e2849ef2f6aa323a0f656113006 0x5a973cc07bdf7deed1ce5944e44dc6a4db69a8c5b2269b036b59470010c9fd8dd3f61a7c0609f5928bbbb1b575ef388cc23e8ccde79b2e6b61b246413f3bdecfa9864b77c3b5a453a4cd37b70f7947857f28197ea2032c57e5d4f78c88e10f006) (P 0 0xb1143bd79fd0f28df2e4c6f45bd4851ed66452c383a47a878a590519c0bd387d9b9dc97700651a5abced630b47e450ee99568515df413ef22dc22110e7c36c301189a1c1ec16e6e0c2650913e865f00113006 0x377da741c2f24a47a0c079131c7b549d2ef65b9ec9c7821f94c86a4e413c48ad906e5ff6bd9d103f6f436739ebe54cd04a7ebdedf5b49c279de2d0e24144481e34478481580b67345bfb06b0eb3cb6380c5557b9bac1534e5b6a4b03f4067b4c5743e5426e1ba84580fb006)),
B 0 (BL 3 (BL 3 (P 3 0x5a91c21be1f1e3e72c3ad5bba7047695bbd0078933037994f809d809f1e52b0f495ed80a909855aa91a229958c94d0598e29bf9b4a7f7b2e5c4505b3256006e0494cce663767503d96355fffa47ee4808de227193f8229abe557195f636242df5070f75161f89494441980a8e113006 0x5a931dde3822b69a798696e0e46dc1faf9066b8b77101eda11278d56930a963258f99a786df80387a42745faddcca646fd3d443cb9e36ba6e4dca73512693e2af3c657d4229cbde2e7e0c92b3e845321a275397c42ebdc53918cd40dcfe11b006) 0x5a98c6ea458c22d5c4c7599a57aa1dde73da5ef1a8a27af5c68cee31bff1cd4cfd7f7ce10dc34fe2004b640a356db22529005b3a43123a8f2195774260db2788fd3977220db6acf39543c18be3d6e11b006) 0x5a95ef77de287595b70e85716ef539a16e80a2a927e44f09f88d03cfa13aa4c8cbaed8524de31596390c36b321596e58cd409ae82fbb4ed03bab3b8b76f4f0771a23c3770a3fd64a18c14bbdd97326b6a6603b4f0c72fe81aee1a39f09e12b006) (LB 3 0x5af1ccb19851ebff89a9814378af256ba80cb31e1ac6408cc1e5b6bae969d143b32a5fed8a1413bad4dc96cc44eec4cb646bcefbfbce07e1730bc9c694879c767a8280df4e1fa57519debc4910ddea418c870085e77f14b5071de6ba8bac2920d15667ad3c1cb88662616113c0ff006 (BL 1 (LB 0 0x60bfc657c486b92d0a313b1d680fc7bf6de79fb990879c9a8d4c33e97405881a92acd686dbe83b4a65a8e31b237e7ac2300309a090547bbc03904e85e671248c069a58fb17b5b17f28cd1cb00b475fd97b2e575512c810b006 (P 3 0x60bfc7b4744f2f07c7d77fe612b35ee632bed761b3b1ffc50be88ef878ed345db6e7af276a1ddb5942703b3408a46b97cfebf84995b21b64cc6d7fb5e0b5febabf7f4c180b924f8005e26b53811ea7fa5faedd9597cfbf40abddea6de900f7006 0x96e687a25a3411c4fef2f96c87ea28ec60093d0a5938570ac7b44b2159b8bda96e34d269e80052deabb37843925b9b40bd9499c22c6c49a38f9d06b432105cb671a2223efa98ae16bbc605f9b717a447802871a59475a8d504db338628f7cb16a723c8bd48350c5d8580f3006)) 0x31762adc6dc747daf555870896f764a1db8c43a6ce0499fbbedb7e7eecca89a317cc12b15d40c8d00482dfaff50d2e0413af64a4c00b02f53279b8f7be5bcf88451bd28b4f55901ea93e0df402b7cd24cea9a776c610f006)),
L 0x5af187209e2dd7d6dbc705ac114d366c9461e3efd056f6d8dbb23cf6d5cb9b6f05bfd83889690ddaa66cf6abd3d36f87aa5cc52aed6bc833920755aefb9e1692ca5105b0bdaca90b5eae85cfad77ae530440ba32f2d1b96e329eb61b7f7d28eaa91cf76ce4107006,
L 0x1d66d4d69998171a4bb7f49bd079885,
P 3 0x42ab80e3857258c1d6 0x42ab58e3849253c38e,
P 3 0x3176f79f093321c2fbca9280d55f624cd4dffd09b4cab48c9d8c99609f608c23482c2c0a834d7d42f124cc44dcab84e712b9e95d2ba574ae95db27484a1b5ba0a8f05d49ac57d1945ff368e164c0ed0b13c07f1de8b6718b0d30f600e0f7006 0x317624ecf07b3b52c94c65bca696c002a80b36b0ff22f607c62b45a07a129070424d7f27c25cc6ca71414c3eb21904b12c4b12c4b1b61fb27525b6ae1833ddb0ee3d19855962b4b2ebc1f977eb083b6faf706692460eb006,
B 3 (LB 0 0x7a164f68cf857258418f (P 3 0xf42c9ed19e17c06d 0x7a164f68cf85d258c08e)) (LB 0 0x42ac9ce384d257418e (P 2 0x7a164f68cf855258c08e 0x3176f79f0a18f6793a41951fe31bb399bb8957bdbcc34d1df93a84775e759d0eb2b73ff7af4c493fa1c50c103e6776e5b96e5b96e6a142c2b9d021c437b583b70ed20dc9095bda27c7e4eca035507c4f4f6be7ec460ff006)),
B 3 (P 0 0x7a164f68cf857258418f 0xf42c9ed19e574115) (B 0 (P 1 0x42ac9ce384d257408e 0x42ac9ce384f21741be) (LB 0 0x42ac9ce3851257c08e (BL 1 (P 3 0x42ac9ce3853258417e 0x42ac9ce3851257c17e) 0x42ac9ce3855258c17e))),
BL 3 (B 0 (BL 3 (P 3 0x8016c 0x7d0469d619c06d) 0xf42c9ed19e19c055) (BL 3 (BL 3 (B 0 (BL 3 (P 3 0x80174 0x4000165b406d) 0x4000165b4055) (BL 3 (BL 3 (B 0 (P 2 0x8012c 0x4000165c4065) (BL 3 (BL 3 (LB 0 0x80234 (P 2 0x8023c 0x4000165cc0f5)) 0x4000165cc065) 0x4000165cc06d)) 0x4000165bc055) 0x4000165c4055)) 0x7d05f9d65b413d) 0xf42c9ed19e5ac115)) 0xf42c9ed19e57414d,
BL 3 (B 0 (B 3 (B 3 (LB 0 0x8010c (P 3 0x8010c 0x7d0051d61ac065)) (BL 0 (LB 1 0x855939c619c065 (LB 1 0x855521c6194065 (BL 0 (P 0 0x8012c 0x855521c619c0f5) 0x855521c619c0f5))) 0x7d0051d619c06d)) (BL 0 (BL 2 (BL 3 (BL 0 (BL 2 (BL 3 (BL 0 (BL 2 (P 0 0x8023c 0x855521c61941dd) 0x855521c61941dd) 0x855521c619c0f5) 0x855521c61940f5) 0x855521c61940f5) 0x855521c619c065) 0x855ac9c618c065) 0x855ac9c618c06d) 0x855521c619c06d)) (BL 3 (BL 3 (B 0 (BL 3 (P 3 0x80174 0x4000165bc055) 0x7d0051d65bc13d) (BL 3 (BL 3 (B 0 (BL 3 (P 3 0x80234 0x4000165c4065) 0x4000165c4065) (BL 3 (BL 3 (B 0 (P 3 0x8023c 0x7d005f9e5cc305) (BL 3 (P 3 0x8023c 0x7d005f9e5cc395) 0x7d005f9e5cc305)) 0x4000165c4065) 0x4000165c4065)) 0x4000165c406d) 0x4000165c4055)) 0x7d0051d65ac13d) 0x7d0051d65ac115)) 0xfa08d3e3ddb2a57414d,
LB 3 0x801cc (B 1 (BL 0 (BL 0 (BL 1 (LB 1 0x855ac9c61a4065 (LB 1 0x855ac9c619c065 (BL 0 (BL 0 (P 0 0x80234 0x855ac9c619c1dd) 0x855ac9c619c0f5) 0x855ac9c619c0f5))) 0x855ac9c61a406d) 0x855ac9c61a406d) 0x7d0051d65bc115) (B 0 (LB 0 0x8016c (P 1 0x7d05f9d61ac065 0x8010c)) (LB 1 0xf424a00a9e5bc115 (LB 0 0x8010c (B 0 (P 1 0x7d005f9e5c4185 0x80174) (LB 1 0x7d005f9e5c4185 (B 0 (P 1 0x7d005f9e5cc185 0x8012c) (LB 1 0x7d005f9e5cc185 (LB 3 0x7d005f9e5cc1c5 (P 2 0x7d005f9e5cc39d 0x80234)))))))))),
LB 3 0x8b27c (LB 1 0xf42fac2a9e5ac115 (LB 1 0xf432b96a9e5ac13d (P 0 0x9221c 0xf427bcb89e5b413d))),
L 0x8b27c,
L 0x8b27c,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q7:Row 7:=⟨BL 0 (B 2 (LB 3 0x3f28e388a415c11c4bab41c6b0d3b06eb5241b90e18fc50e6566b73b5483a24389600e3039f5d1ebdbf92a2c1b90e029203edb6388f0d7a472a611b8f9576e82ee9f0818ad (B 1 (BL 0 (LB 3 0x428a070a67492a977647cd1269079abbcea41deee3e79ef70ac8dcd4b09c8367579169d5f0dcb2f43fcc1b8e7514cbcd960fc46d7b52e81ed807d845 (BL 1 (BL 0 (LB 3 0x24bc5336a88ca4c907541c08381d (BL 1 (BL 0 (LB 3 0x24a2997c331732c907541c085825 (BL 1 (BL 0 (LB 3 0x24a2997c331732c907541c08691d (BL 1 (BL 0 (LB 3 0x24a2997c3332c2c907541c086945 (BL 1 (P 0 0x24a2993a6871df4f57babac35ce5baec3108489d 0x24a29950fd31ddbc0b9e3c78f1e654e08389d) 0x24a2997a5cce31ec6bc41c08589d)) 0x24a299c3587e931f8e46e4001e6a083945) 0x24a2995eccce3207fbc41c08591d)) 0x24a2997ad8b7f6a8ed39aa07d84d) 0x24a29944da22a3c117541c08584d)) 0x24a29960e7e114292a82aa07c825) 0x24a29963f988ee95a7541c082825)) 0x24bc5336ef0dcd416412aa07980d) 0x24bc533d900217f852e41c07e80d)) 0x47df4f09da8c2b8335467f1c0758d5) (P 0 0x8513f66507a31c5dc50cda92c61d4452de3c1c29c8142008c0e478598e5879b25e3230ac0128b8b4e69941b907d82fc06e42172e4c1b90ad6fbe06e4371f91c1b908f2cf506e42f57c08982d 0x85138f090ec58020e07d))) (B 1 (B 0 (LB 2 0x242d075add9e9bdf92653493020207d (BL 1 (P 0 0x121680fc5eaf0136c5c020a0bd 0x485a0840522dcc13b74b2be4b1fbbe8bc4c0c791bc03f73d9b2d1e9cc6e903f86ccbb7c771d0a29ac1fc6c97dffb5d9e07a845) 0x1216820ffec8934eb05020207d)) (P 2 0x121685d4aed39c76c58020a07d 0x485a243e922dc4b142afdb96e5b96e5b96e94e7bacabd220f95d648e4ae2f1ae812b70304275c95e0e63f547a2d942fced059af8207582d)) (B 3 (B 0 (LB 3 0x8513b2d58f9b2ba15bfce80f006e41ca7184ab446f793f0e0891d5e45e1d06e42683a2e48971f065774e295807394914e24209a4ba28a084bb8cff7820a22c5d7606612351c6ff838407f845 (P 0 0x121680fc5eb9808ec5c020a0bd 0x485a03f1d22ff5f45f462ee1e1c07e80d)) (P 3 0x85138f090ec58020e0bd 0x24bc52ea1ae7dcde8ef1c3a27ed9b1ad615bd8dd2e607480d)) (BL 0 (B 1 (B 3 (BL 0 (LB 3 0x24bc53368cfaebad77541c08381d (BL 0 (LB 2 0x24a2997dd087320817541c085825 (BL 1 (BL 0 (B 2 (LB 3 0x24a2997c15ce320817541c08691d (BL 1 (BL 0 (LB 3 0x24a2997c3179c20817541c086945 (BL 1 (P 0 0x24a299301271df5110babac1a22cbaec3108489d 0x24a299403e6d00fe75db4e95d07e89d) 0x24a2997c317b7b08d8441c08689d)) 0x24a2993c3bd2b5f399de3c78f1e654e083945) 0x24a2997c317b7b08d8441c08691d)) (LB 1 0x24a2997c15ce320817541c08691d (LB 3 0x24a2997c3332c2c907541c08691d (BL 0 (BL 1 (LB 3 0x24a2997c3332c2c907541c08689d (P 0 0x24a29adcdf5110c510c1a22cbababaec3108489d 0x24a29a320dc156c67f0a80e7307e89d)) 0x24a2997c3179c20817541c086945) 0x24a299b4ad7ce7c399de3c78f1e654e083945)))) 0x24a299421d00a086ed39aa07d825) 0x24a2997c15eb7b08d8441c085825)) 0x24a299dc7067e52ade82aa07c81d)) 0x24bc533cd61fc5c6aafe054ade6a08080d) (BL 0 (B 1 (B 3 (BL 0 (LB 3 0x24a2997c331732c907541c085825 (BL 0 (LB 2 0x24a2997c15ce320817541c08684d (BL 1 (BL 0 (B 2 (LB 3 0x24a2997c3179c20817541c086945 (BL 1 (P 0 0x24a2992ae771d867e5babac35ce5baec3108489d 0x24a29933887f085687e5bababababaec3208389d) 0x24a2997c317b7b08d8441c08689d)) (LB 1 0x24a2997c3179c20817541c086945 (LB 3 0x24a2997c3332c2c907541c08689d (P 0 0x24a29adcd867e5bfe5c35ce5bababaec3108489d 0x24a299bf085687f387e5bababababaec3208389d)))) 0x24a2996954858c3b200000001e6a08391d) 0x24a2997c15eb7b08d8441c08691d)) 0x24a299dab767aded7839aa07d825)) 0x24a299610370f8992a82aa07c825) (BL 0 (B 1 (B 3 (P 0 0x24a2992ae4371f58ea03db96e5cbf4b906e5f9f908484d 0x24a2997ad8b7f6a8ed39aa07d84d) (P 0 0x24a29a1e0262cf557b079c3c5393f4b906e5f9f908484d 0x24a2997fa86bad5ed35baa07f84d)) (P 0 0x24a29adcf4e6cc05fd275cbf4ba13b81e6e5f9f908484d 0x24a299db50b8aefbed39aa07d825)) 0x24a29963fe94af3380a4aa07e825)) (BL 0 (B 2 (LB 3 0x24a2997c331732c907541c085825 (BL 1 (P 0 0x24a29936f671d4f5e5babaca3f2cbaec3108484d 0x24a2997af600db18ed39aa07d84d) 0x24a29ad03a8b110b2739cf78508484d)) (B 1 (P 0 0x24a29a621b73af573103f7eec94c865d76e7b2f908484d 0x24a299f6e0b8ca8bed39aa07d825) (B 3 (P 0 0x24a2992c9ddc7a6704eee773cb1983f73f31508484d 0x24a2997ad8b7db18ed39aa07d84d) (P 0 0x24a29a4e82c0fb96a32f10cf3d1983f73f31508484d 0x24a2997fa86baf17d35baa07f84d)))) 0x24a299c17b71af317182aa07c81d)) 0x24a2996cbe0c1dd7ca14aa07a80d)) (BL 0 (LB 2 0x485a03f1d22de79c15fc01df9ee57b9e89d6d660e46cf232e7275cfba3dcf93b7d9bb6eae306371119b34e2f5f74d310082845 (B 1 (BL 0 (B 2 (LB 3 0x24a2997dedebc2c907541c085825 (BL 1 (P 0 0x24a299338471d33ce5babaca3f2cbaec3108484d 0x24a2997af600db18ed39aa07d84d) 0x24a29ad0a8cbed540739cf78508484d)) (LB 1 0x24a29adcf20bbd03f7ad136138c86e775ac1508484d (LB 3 0x24a29938ae957ad57c0eeae5d2d84af73f31508484d (P 0 0x24a29adce22fdf6682ca3f3557babaec3108484d 0x24a2997fa86baefa8a5baa07f84d)))) 0x24a299dcefe1c73598c9aa07c81d) (B 3 (P 0 0x24a29936f671cfd1cd2cbad11fbabe5e31084825 0x24a2998c47ff85578e4dc86e5e6a082825) (P 0 0x24a29a15ad32f9fa7df5ede7d041ef53bf315084825 0x24a299831ddf64a5f25daa07e825)))) 0x485a03f1d22f11d128fd8815cb7a20c7207980d)) 0x485a03f1d22e36b779251ffa829df17c407480d)))) 0x121698ac1eda1236b0103683e03984083783e0002125,
B 3 (B 0 (B 0 (B 3 (LB 3 0x3175803a0ce6999e4a2a3b8b8c1669357396982a3b95e60c098f89ca6bcaaf762c2fb285bd69e4ab468e90ce9f43fa19b58a2b4857cf4f309875154551cf63bf153f33b3732dcc88d76a490e1567289a9b5d0a9cd6131006 (BL 1 (LB 3 0x3175803a163181939de526a5d66e1aaafe4d4601af3e5619febd2f8535eb864519c67acab66c22474d9250aa9bd1f6e5b96e5d37fc4cab446082350608c219bfc1d3af40e10b96361092cd0e296c186b791f38fad6125006 (P 0 0x8268e190e3a0f285c3a6 0x96e685e3337d9a85ad4ae2e60f2223563f95f196aac43f40f602f19fba4643590f9ec14871bb73022d6e5ab9c3694e31b867166554dac5e10ac1e39f82c40a7bccf08e4e61f1e68af9bb459d1925fee4da20b2fc927b00ced6a5733998c66944a07718d49660e0896274e1a90033389220125006)) 0x3175803a0a12804008010020140c50eaac83aab20eb0d95e40c5790315cf9b72690dc9a4371539ef8704be1c12de4606b9eb3f9306fe4c1bf936a6e8879ba21e6e88f5f06fb7c1bedf065751354d44d5351340b2b80ccae0332b62690131006)) (B 2 (LB 3 0x31762adc52ace1fc94578de5835a7a382ee218f7182b40abc58a486e74c33a7e42f503434618180729f3ee329e6776e5b9853eaea387101e287e7bd576d61ab804772f63413d2c7977a89f59c36ad6cfd3a3afded612b006 (P 1 0x1e2e1ab60f5cf3437e809d1acd0a68e1b4133a4dce29b4441e8594d17c7c138a72e59f0da236298cc7dfddac747025336c417049315951dd0341936571b95a348358fe7119b6e50ed7faabc570735b8391589faacf22122b30530247a096a4602278c515a52d258131006 0x60bfc7d221341e29aefbc42ee3e33c1212b542a648766cdf5eaa89735a5aea6360a9d27148ca1482a4b70c85e29e68b3ddbd06afd6e632f23031dd512379a1bb88fc02e4d355881a3c30f4569f6df182c2a7642676c8137006)) (LB 1 0x1d6dba3750c31037ead0cef9007f80d (LB 3 0x1e2e1a9d27c6fb1ff5647f03c830dac06ba656d2c30752589d54aa488e362e5883147a6f40d93eba90904227b7e7bfbbcfd04b259dfd2a363ee9cc7aba36661b39c808ed38d356729726a05b43b39ed66a652b9cc79c206c8131006 (P 0 0x8268e190e3a0d2854286 0x96e6864916193e69751b57b3a4ef363635eeb5e1efe4d4b57378c82981af0c3c2a463c4be7ce3e43eab34c44b2f71fa1a2f84844cf8952f0de3a424e8b6ec2ee59ffcf0357e374c91762671b5e9808c7302841f91ca5b8ecbc8c812b006))))) (B 0 (BL 2 (LB 3 0x3175803a43188809e8ab1b85012da1a5e913ef6adbcc2e78c3bc820575c5062dd9317cbdacd440cc1c0bbd9c788a3dc95eb008b976f0c35033fc0b28b1c570e0381fc3fe205a105ca4b1670e90012b006 (P 1 0x1e2e1afd60b72967b93ac7820cb6ab837cec447409011aa00b9a161ae16db8ceee58439387184f6a7121b051ae0ba986f6e45ea4b0653642a24292849d49e2a34dac23cdbd6beef7be98375434099db1b8a17d2adbf10f4fe6161ca1fda2fe9011b006 0x60adab084ee33b909eae1d775e15f7a6763ee7f13707187901d13d0e61d838901a297836be63acea0b1c0bcab10822617e8041d69744e4cdddd1953dd4837f67e657356c037d8b6d2638c5a2e5700131006)) 0x977408b2b5b58f2e1be03e95ded52a5cda0557cebc388148e5d25b4da8a627fc5d904042ed14806f05bfb0a20ed8f260dd095a82de6f3000a2c239c4063ccf26823f078bcc2f215584f0f76f07a3dc73f298b96279c0c4cc0711fd663483a531f045d45cee8e7f6b65811b006) (B 0 (B 0 (BL 3 (P 3 0x60bfc7d22144d384dace812bc7723b796629bb0e251e0bcf82a4fd2b8c32f42a235a3179d56b71d9c95a682a2380280263bc95c7522f2c59b60fe35b830845a5b996ba550d5aedb36c034b855cd4dfe9513537d892c811f006 0x1e5996ab8abcbef5cb1027cf526a648eba5e1b00ae072c1c1c98c5f3dae4fcb8d7cbf6a238dd445ee948254882769ec648218333c770767891560040bba8f9ac505feb0303e9557f0bfff0e57b2156dcb27a46dcf647892c810f006) 0x977408eb503e64f4ae734b0de11615b22825d0f02702e71e2cc5f92edc19715d22d07d634ff4aca1839f474a62602ea7b5acb971badd56c0f29f19a1b3319d27c70a9de9f609e57caabd640868fcd3085f58c3d49d54e50a34b0e86940192a0e729010f006) (BL 3 (P 3 0x60bfc7d221650b4517c17a294fb5b1ff265ad22616ab2de0b0f8e914aa36b32a61680b2d5899a2c65d1c0c3822f2631a8725e5115d34d40dc937c53dcf1098b80e453d704417526f1b174374e1b0011f006 0x39b10206c669d88435e1ad140838d5) 0x39b10206e3af6a4bef35c2140838d5)) (P 3 0x1e5996ab8c1d244eb74b3d1ba82490ec791444c8d68d2dfc47112da9353b2a1d353b24833a2e68501cb03d2192f0cac4064295060e2c82839caa0365abd8075e4180d1653729ede5bf28ad2d759ccf4a3e81b3b7a8f6f92f500c7c2cba1a6d543eceb456060fe5810b006 0x39b1020740f1f2b58ff0fe140819ad)))) (B 3 (P 0 0x201e666118a85e613e3a57b948723ae5629c978c765a2ca775725c765f3c819a503e4abebca8bce7b81c8edee0a0f6d2d0e9402455a15b41a28437ef1841ff86bd2e4de2f15e40b7adbfd148aabaf41370e4522065d77e9dbed783bb4bd4f090107006 0x3f1971bd934c8a0d3c114e5d7ea89e222b0e71321ae00900905b5226ad6607980d) (P 0 0x1f41f851bda245dd24a414077815 0x7e3147ed7ec5801c60c5))) (B 0 (B 2 (BL 0 (B 1 (P 2 0x136ee67bcf4208bcc9e04fbf823a7a6c0dfaab145a3a255570bf7f252b8867f519c201469e7d4049863fe7d4f188945e0952e6083db4517478fcb4efde7b2cad7c3f1ccb0de5b7437229b0cb3e4cad2f3ddb4740e9c9d8f1d3624d8f36e2fdaa71e398fcf47c6fe4bbea411f174aa5384c83010f006 0x3dafd5c75070c845f6a61da107fa15) (B 2 (B 3 (P 0 0xcb66aecc3b3ca43f123a0b2844246 0x397b2cc715e61ddfd86664140859e5) (LB 1 0x1d6db8c1edfe042c23053dd6a07f81d (P 0 0x28ae23480b448e3a0d284428e 0x397b2cc73f3e2bdb8669d6140859e5))) (BL 3 (P 0 0x1e3d4a3a2fdaf2feeec1e65cc2eb04d84b6f3e75e610126c11f71a4f5f492aaecc41dc6ed67ca0c69eac819fb9f363f854b7925177c5ab6e672b4ee263481e57a05211877ad51e7b099795ba773ed5ce4d62e1616a26e10d8113006 0x3b13281880d5900dee2ae800e833605014abfe47006e401b9006e401b90077c68ec8c083825) 0x1d8948a489567729a73b46cf0d768c008780d))) 0x429d3bc59415ca61dcfb689e25b44069f98bdd701d2e1560799708a1cfe008180d) (BL 1 (BL 0 (LB 1 0x4289f410834d7620a217b1e8a846e4dc9bab93e7543c003726e4dcb72372dc73992542ea18e50173726e4e4d743ffb70dc9b93726e4dcae0d807d845 (LB 3 0x4289cc7f4b4926e5b96e5b96e5b96e5b98724322cd46e5b96e5b96e5b96e5b96e5b96e5b96e5b9dc6d84a4d46e5b96e5b96e6d9f407d845 (BL 0 (BL 1 (LB 3 0x24bc5334d3fab661ebc41c083825 (BL 0 (BL 1 (LB 3 0x24a29960878718f1ebc41c08584d (BL 0 (BL 1 (LB 3 0x24a299608787173907541c08691d (BL 0 (BL 1 (LB 3 0x24a2997c3332c2c907541c08689d (BL 0 (BL 1 (LB 3 0x24a2997c3332c2c907541c0869ed (P 0 0x24a29adce7ec57c357c1a3e5bababaec310849ed 0x24a299b14193796eae5b9373b9dcee773f3160839ed)) 0x24a2997c3179c20817541c08689d) 0x24a299e1776f03fc0b9e3c78f1e654e08389d)) 0x24a2997c3179c20817541c086945) 0x24a29adcea0e94ab8e46e4001e6a083945)) 0x24a2997c15ce3207fbc41c08691d) 0x24a299dab767ae090839aa07d84d)) 0x24a2997c15ce320817541c085825) 0x24a299c0e067e5466e82aa07c825)) 0x24bc53368b43a423a7541c08381d) 0x24bc5440f6fa347895054178608080d))) 0x47df4f09bd41223e539579cf78607c8d5) 0x429bc32af7d65033fd9abc3c8c9287b1cb9402a3778bed9ce7f01f08180d)) (P 1 0x92def8bebea9f03783f03703d03603b0002075 0x1a11e83e085803703e83703e83603d8002075)),
B 3 (B 0 (B 2 (B 1 (LB 0 0x1e2e1a502d62925c4300e127f42a06efc68305e133055d91d6cc6d924942f0c711332a4def34bf5402afb6caf68058ceab72d56b62bd26b8eab4cf8ffbcc4aedc66431b24b8a8e75c7312e55ef85a532db5a376f419bca4318eb1a8673b7609e12b006 (LB 2 0x60bfc657c488eaa571a9ff3bf60c0332ec337f34b4d6753f862c6f8d75ff21f75211001fe5de13f62e4f03ee1f802481da65083cbdc02a01b88e425638eebb60428c07c8e194a372edcead477001b3fa2f12aa6180c812b006 (LB 2 0x96e686271f726cda535799bb283e7428ddc770c6f8ef5d04f792c70407152703dbe87802c62fae8abe6d2ab315758ab2c589fa49d1f4ec6a5ccc432d32bd6fd14017bde1ac1a325da8f619886b9df322fcbb9ff9d14b4ed09a0c811b006 (P 1 0x39b102072fe6a02da6aa01660819e5 0x96e6868d0161ac30daa0c2c1a0247d9706bbccc14322cc88e2205548d0be3e818fae433528c568d14cd4455ece4b4b75067d3d942bec2023c1fbc00a7ee5451daaf9862c3fbaf18136332e6ef6cd668520fbabb8f7a415366a961c34c68f5ee68c9011b006)))) (B 2 (B 3 (P 0 0x60bfc657c48e0211378a19236cfb347643220d84c77d93bc7b9670f474c4841560d789a74ceaa612bb2b09a17d98717de4a5098dd835e405f0aad54849f7c595bf4eb69ab5818328c1415f64ddf00137006 0x96e68544b797a8ca6679955ec3c2f17f90ad3c6f2274e0e9da415ce5dff163e9da675c34a251808313d2acd8f21cb41a8529f4d781a4431a317391b8fb9a18d1d499451c8ad8afd3569aab89dd81a1c047d8e54ca3ca6377fc743adddeef5b16749011b006) (LB 1 0x400a050570c151cd863198a130e3d628bd23eafa8545eeab5e3601a28078996eb444ac01b97a63ae2287c6e8a52ceb55ca06ef7f95980721941d41573b50da2d7aa04efbe457b9f79cb15902e78a01dac15863c7f493c9b32e6103006 (P 0 0x1e2e1a56f845e717f05a49db286413c505113d7ec3c88303c0cff8269ce6bebc07676eac0949a47e2c92bb42b081fa08401f7fbdb9f2bbbd96928475dcc4d22aa840ecae0ece08aa91ff834fdab730610e12b006 0x1e5996ab8b6cf19fc885020cdfe0c438a2ba0142afd22d736b93dca6f928a1cf6c7b5728686e5917a4657799b44561dc0515e411ac713cc0cd87c65c3d589336f7c435e6b297dcc00a0c7830c59b823ffdf77a5397d43af20db4a1e4b0ca690a92987b336026bd89b31db1fa40d62011b006))) (B 0 (P 3 0x1e2e1a7101a805aebbba9d26e7351a8e1f1f2ae4ae562e9d57a4252d1ed5dda587a124c8a84f6e1da16fdfd2b78be01bd7434fc482d5149d4b6fff4166397d3a021ad43c337c332ab93a1288dc6aea8300131006 0x39b1020742aca9eea724c41b085a15) (P 3 0x1e5996ab8b6cf19fe042362fb16e03f5f42ad0ac1b4bf055e3b9fb0ae9199f48cbae8434d3dc80f30f18a6258f39048f1b703a82a0f93838828a465c2d6267d17dbb47adf091c4271f1841cfa5be0a7979ac00b410355765ed525ad82ae42ee2cc4779a7b30b0bcac8ec59fe4ba62011b006 0x1f94a7dfa799cc7dd9141408180d)))) (B 0 (BL 3 (LB 3 0x60bfc657c492900d9cb43daf65805c310e74a5ddfc1e5dc0e513e3ef2933e64084c07e2844428ed2db125250aa9bd2d365b98e410c199911aa87eb2eb7867f16f603d58f40c6570baee173a98d237c63811e7f38fad6125006 (P 0 0x8268e190e380f205c206 0x96e685f9d779df53cc0efd564a030c68a208ea3399b9d64e81553b5f97a3e07e03746f33d19567eaaa5871f1b8f1449dc4236a9328a4b1fa071104908355c52d1074a450c73fde9a5a0eee762500a4c672702223e4e899c4b96ff82f27c86ec7310812b006)) 0x611eafcf3585f14f07adfaaac08887764bd7544bd74d62756a1133d2ea8b6057087d822481cd5d3fa0a7a715eb53fa9f38085908ac239ff5d85deef3c4cc623fd37ad4a1eb5f01db8a6501b901b901b902387f4f2612741d64605423da4b2bab821ffbb270df4fa588b40633deb188fbcabedb95fd29cb9225b1e765aca1ffff313f9610f006) (BL 2 (BL 3 (P 2 0x96e687312646af7c1e442bfc4208f339785970877e563321770fbfc9dca8fb573f6b5d1f4fd8bdf020d3e4be589539ede31a35ce83481e49e63a7173bd34a25dd8e745b56f0a450860c77ada099d035b4b51ac1bcabe341f0c979b4183a466696e90117006 0x39b10207319de5abaafe71660819e5) 0x3dafd5c6f6a798137dbd8166081a15) 0x3dafd5c6cbc1a7ca087d84140818d5))) (BL 3 (BL 3 (P 0 0x1e5996ab8aa0ecd7f186bd97f5916618e063b803654dde422cd5330739634adc87a8cd075a1f629a12ad394440da1c6b17130a801e5d1bf29500227d893f56646d5f395d3833692616c98ff34b0219bf0478e2d77bbb202fe912fc10bd58e890107006 0x1f41f83716d3a7b6559c43a2c079815) 0x3f18b7bf5b4b8d69d992601b9113a01b912f2fec89378181e089d19d7090a0706f80d) 0x3f198e00bb492742c0317efd3be4ffe493dc0f157f2a7a2d18d729c7cc26882de8ea080028f07780d)) (BL 0 (B 2 (P 0 0x4dbb9996cc76ad1e356a4c967a773e3d7e2539162e77eac68618015cbfe6a337e3410ac61042c36d16ae44c4f53f2cffa25cb6d641ede9bd5d6e31361c8879d19ec13948afa5da619ca4d4b73b846acc14b44c67e397ddd6dd537923117c3721b90dc86e437230c1d3d739da232017b840b168e824634523877117dec1ce94f63a20009c1f60c823521bf0d9d8ce16941b2297bfde97438698a16b333187bb087d213011302e 0x214da7f7f0a8c2187d841408185d) (B 1 (BL 0 (B 1 (BL 0 (LB 2 0x1fd6e124394abd2f51cb6cb66613e4e6e3de5d7689b334e5ea8c071166813d770b6afee90b4fa32b150189e4efdf4e476b36caabeb49f7139271c0a4f256f231b930d8c8989ce51559732011f4f79bb46ac73b8b7062f7ee34a03edf94e548d246719c590854ee0117006 (LB 1 0x214a535255f0c68899135808281d (LB 3 0x3f19040e474926e5b96e5b96e5b96e5b9816a5856146e5b96e5b96e5ba4b12b6e5b96e5b96e5b9dc68bbf68f6e5b96e5b96e6d9300828fd (P 0 0x1fd6e190e605ac2fb82ff2269cd2cc355396911dc919e5da3ab6f2027cfc380ae3a29c151fc78f633731d70e1114a7e883d78900e49f18507b9a4a69c97523e9b2c60617fdcf5ed9dc29746075cb3df35327cc67c75c867d7398c3cf21afb51810f006 0x214a53b4e9a02b66666350087825)))) 0x428c3b13734929e93afc0138fa770372070848d4e800a55f91c0dc821f2407d81d) (LB 3 0x85147d83febfa01f60bd (BL 0 (BL 1 (LB 3 0x24bc5317893f8d68b4a358083825 (BL 0 (BL 1 (LB 3 0x24a2997c3318ed6830535808584d (BL 0 (BL 1 (LB 3 0x24a2997c331732ad77535808691d (BL 0 (BL 1 (LB 3 0x24a2997c3332c2c907535808689d (BL 0 (BL 1 (LB 3 0x24a2997c3332c2c90753580869ed (P 0 0x24a29ab3a65157c357c1a59ebababaec310849ed 0x24a299b3d713b08ebc239373b9dcee773f2520839ed)) 0x24a2997c3179c20817535808689d) 0x24a299e1776f03fc0b9e3c78f1e648a08389d)) 0x24a2997c3179c208175358086945) 0x24a299f29f0ad4ab200000001da6083945)) 0x24a2997c15ce320817535808691d) 0x24a299dad313227ade81e607d84d)) 0x24a2997c33347cc132e358085825) 0x24a299c0fdcddb9844cae607c825)) 0x24bc531924f73207c4a41c08381d) 0x24bc53fc04a1981495700f6c208080d))) 0x24bc5314debf225ccc25416c207c815) (B 3 (BL 0 (B 2 (P 0 0x1fd6e06f1968842ceffbe50fda13e4289684bd45fd2b34b72d7268b8be5ab176d18d0cfa0ed6be8714efbdf7882b495e9736ab8328c9f7139271cf497256f231b924aad79b7ce51464d5f1e5ee879bb469980bb7dd9599ce349fec39e571fb86a6719bc85454ee0117006 0x3f19b8ccd3492006e40a56002957fe47006e40c7d400dc801b900389f3cb800dc8023aac083825) (BL 0 (LB 1 0x1f41f7a286d94aa4b6251391b9dcee773f5c408781d (LB 3 0x1f41f7beeab95ee7be54ac002118087825 (B 0 (P 1 0x352aaf38401d5c5aacb507decdc43bcf8885ad11e91f57610908a5ce5ae679d011d7800c76678845456ba7ea8764df388a636371704754339961e71d57959bf22db7e9eb6f5f7d0cd5f6c7bc8a9f7e9093db463dc24b055fe0c05b482c408614c33c6ee011319e 0x1f41f7ce6a20edfd421358083825) (P 1 0x1fd6e0c9a959a0ac96fff3259c9d62952cde9b553dc0679acb06c0f4f772c4a639a85f1615f2ba628b0349de14a6b3f9e2c0ceeb68f20b1627f1b91b91b91b91b92835674d68cde49d5e29176f935c26c65019908fffc25d81a6a9af469d6fd172fd1cb7106a8e011b19e 0x1f41f8b361be9571c6263c78f1e67fc08584d)))) 0x3f19b8ccd349262d673de4d00aaffe4700dc80ba0d1faf03e2e9b6f3f3cb800dc8023aac083825)) 0x4289c1dd7f49206e46f4cbbfe4782ee0bb14ac25aab49961284c2183808181d) (BL 0 (LB 1 0x1f41f80c8b88f1b4c1ed1b08580d (B 0 (LB 1 0x1f41f7b9e076a6056ddca936dd33cb9c9f5cc08181d (LB 3 0x1f41f799ca40b896495b09c03e3c5a5b96e5fca8087825 (LB 0 0x352aaf38582c105fe6b880fc16c8da7668864741eb4d63d5453fd0bb06cb39ca75813aa58c074ad50025620fad227d801c11d59ee53d20ba2c601d875115fb4c260165e836c27e28d035e3ae7cc279027e05d68b1fed97f4760bc4318113006 (P 1 0x1fd6e0c9a959a0ad6e2fc6fe4da5e58958c5fd7d1ea2f90ed9c218bb8f6180ad511218b82f94c0db08acf4e2ee35848afb09815fe5276b1627f1b91b91b91b91b935c6de3e9818a299bef73c2bcd8118b86326e1bb90ebb2b41cadf2b3a1c4df1c5abaf210ed8e011b19e 0x6a5350161f85c62178c47e974e12ddbaaaa39e4e28c7605deaea53fe6cd50a107b7a4c1d0fb8c06bcdfdca7784a4ce79637e91f6f17e0f52b52b52b52b52b6cfb8f97aff0d141bfff5c3127117f944f11467d09e6c420b9e1c1e2557805fde97f88453eae011719e)))) (P 1 0x1f94a9097c379223f1c0837235ebe811b8c6c8dc8a5621154085825 0x1fd6e1d9592cf62bf03a47bfd0a96c5f6e8d7feb456cc786371338fe59bf123c4d3e97279c739f316f4ccaea37aeba446915f064df0d83fa3352f8989fca5652b29594aca566bf971c5bf7c4834c9773013af215ca83ffe8d4004517e79178f48d09c6b1f3e367f0197924dc2b32a8117006))) 0x4289c73f9f4952b70eef1ae76fe4701b907027ba2025927c00e6306e40226c408181d)))) 0x496fa3893b4997c3edd62342704801c115bab97d50b41e861a9003723d3e10a897fe4700372006e400dde39f38e74a71f02ba28dcda50037238d9000dc801c17c0de006ebc764121d177df8e147800dc801b90037873993f198add7bb90748ad),
B 0 (LB 3 0x60c7050ee58916f651cd6fbfe300cf95728a124d5030b01d59260c80930c699347bdac38c1956a0841e590cb6441003fe0cf397296bb91f59b54d868dd9bb138b9f40bccc366001ea4a71bc4da7cafb89ba5fe21e8d612b006 (LB 1 0x400a050570c69c1dafd8f8189e715f9cabbecadbb6fefef14bd7f23b83596a1be7706ecc506abf2c012458a6e24cdaf3bffbd640eed2ccc9ddd971e2739222309251aa6f91814d1903784603b8c4d4dfa6833b79b78d1c6dee9b12715278fa1a7b10c24a521e86e760ff006 (BL 0 (P 1 0x60c7050ee58c1bdc84799b5014121959bea991e06eb7c12fc1fb6ca0d9dc952011aa3429c4c452308fcb9fe8db66cab606b9ddaa906b52bb744fb39693f94c3a279b20edae402ca893e0c550345333e6a5c1091489a65d9ae363bb4269013d106 0x60c7050ee58bd9b3a68d82f7c8fb5a1b03072247c97cb59edc8b40a3b7cfd68259cf7e1faf1ac14b7202d973284ef078ffea7880cbe778e5719c604a7310e5e97fc177cbb8b9193175b699224e4de57f28e086a44683ad97b7c3ae07e4de0585f7df19fc5813d106) 0x96e685500995cd01b213666956ea1c43e7e9005104d1e997674e93cedbcf6223940b09209ee3eebb50a5089a82a790a8f4378b176c53bcdd4da1e7e046e44102e008478c5832883f3b79f60268e6271c5c85177e69bf7f8aa77c516d08c1717fdf473f79bfc9ca8985811f006))) (B 1 (B 2 (LB 3 0x1e2e1ac94df2ec3b9402ec55310716998fc991a3163fc7127efcf2d5353076a1232e244729dc4a573b23369223e1da3f510d9375af6fde6e388ff84223d957d461fcaea4037206926c3af9133cb5a7d9349a29914a58339e2107006 (P 0 0x60bfc7d2215f614656291edc09c7a325e81a0bcbb0812477e5af5e25425733936e53c4518d8f77d0ec91a2bb777e781ea29c3f117c9e7708831b74a6583c89e60f1bcbe5499725802acab0676bd7d167db1dc5438cc810b006 0x397a3b9adbd02095145a57422e83d664d42f321ea41ad62c0798d5)) (B 2 (P 0 0x96e68681af6388441e4545851d7ac64e460e654ed28f285116e29ab8d46627129caf193092133d7f66d4e3bfd3e86ac2bd06ebe46a6a9a1a0fa077cd33c9c1189471e784d34674d84a22d28f9cc7800c96850c5f15ba7f1577b4ea0251a188082d39984e728c17b185810f006 0x39b102073ce3eb7f45911b09af00798d5) (P 0 0x1e5996ab8ab378e9fc1603b8aed4f436b9a04e77bee0b1905c5bcac0c8ca4e44d76eb66cad6ac0bf0cacf5fea012628ec1e21a241e1f12d62640390b931bec33f10554c4a7e4e150d4d251e5fb68a780c87a638f16b26ac433cf524c1cbe4490107006 0x1f41f85f2788676ae3757da2c079815))) (LB 3 0x1e5996ab8a31a469630eb39fbc68c5fe5f89ee2b042499171fb9d4a2aea88bca6ac54a075528aa70d6315ff1a5fe05a74cecbd0f1872624c6b68049e6029a2d766c45ee615d2ada33ed60cd7e653f4e529b8b1527956dbcf91615686bc87efbdf1578305c1153de664756f0ac5093c0fb006 (B 2 (LB 0 0x1f41f7fecde941238bc414077815 (BL 3 (P 3 0x1f41f8a57694a1fd683b0977e07781d 0xc3bd767c37edd4fc346bd145c8d604d75cec3d4a07781d) 0xc3bd767c2b69d4cc39fac73a077535f2023da07ab289f27351acdef861ae4d2ec03a8ec418dbd1eb68a2407bed108996a9d3aae077845)) (P 0 0x3f180bc04349ce20f5f9d71b91b93721d078aa5637252b89d1b91b955a69454cc655961763721b91b91daeaa1b21b989d3721b91b91b9371e495e62e7b407782d 0xc5bb87d4293f02f864691b91b91ca7122310c8b70593dbc309042b3c5dad54e482f31b91b91b91b91b91b91b91be7fa8bd1b91de7913b041e877111e807982d)))),
LB 3 0x796ae3eb9ba686d77a29d69edca4fc02f8a9fa907d05c7313e3fbc4375f05d98c31e305c3c090c1e0821d1addf60a45da0b0e4a321cebefbc1edf3d2110b4836671d90ca8675e8749c9906c0a7361781377012b2d4f2b53b2f3efe5c0909166b9b29bba53d0b7dbdf0fda9d3290bdc2a815fac0911076fc76971024c036fb51b046fdbad2ddd835ba593ef2cc9ec0f42930afcc69fc7b43ee2c987e35999391dd7e5d7b0781a3cbd04ebbfa7453a730897d053c4b52051ae49892d291b232c1f7f497e7dd8c70f45cfbea836a0ff02e (LB 0 0x3dafd5c6bb4f765088fca025b5a1e3081a95 (BL 1 (B 3 (LB 0 0x1f41f7e18857cf3ec91414077815 (B 3 (LB 3 0x1f41f8b330281e7d311b0977e07781d (P 0 0x1f41f7b9be2464f13f5d1407381d 0x130e9fcb21c3d06165a0cef3c068331e5c19eeed807581d)) (P 0 0x1f41f7afbf8b4a0a6f3100cf807380d 0xc5b625b42939d84adf04b111f946d52b1bbb1b5d5dce0446500d0e4bd9c45199fa561b91b91b91b91b91b91b91bdf75e2b19e69f5d9484435b8c84eac075845))) (B 0 (P 1 0xc5cbae34295735fee2bcf81d3ee471b91b91c08c9e4f3361b91b91b9372a5715906b43ca6cf7432eea71b91b91f5217b997bc1b91b91ba665c0f4a0b4077845 0xc5cbae342c3bfb01b9d9ec8937f3961a7d3a407781d) (LB 1 0xc5bb87d42b13bbdbd1ddef98db3c27a28d575cbc07981d (P 0 0xc5c59fd02920deeafbc5f81b906efbc514bafb2fb041b9372b69a06e84f50710381faa2695852ac55e47c1b906e41ba6e8c04a026cf835e6f49e06e41b906e7bd6d40ff837c073845 0xc5b374a42a04cf7da00299c2484adb9dca3e8b6c06407581d)))) 0x1f94a7c79e9a56dbba0e77721adb07f815)),
L 0x39ae717ab3f8e3c6e5cc38ed0cd6a94062b6ccd6a3309f22a7c407dcb9a47d729907bbad,
P 0 0x1970bf96dbdfe261571b14000914a131af365acf0a7116ee0a9f70d0eff87839722fdfc836ce384241b97ae1823d402e7b6c15362d017a20b93e5a1eae995c8424aa1b66195340cfb2e07e92f7cb684b6ca57a61ae9e96e9f4e243efe8e7b9f7fb84bc184553e35a6ceaa0f724e 0x1970bf78b1b0e96c4c17dcb6e9df41b07d1665be745d28c5e62e3e9f01f2f995c4d4cdfc98a66ea10fd2a92ef28876b2b322d2fd989b7a20a8d9d6d9ef5633b535d30785d28111fdc7c3baecd8c237c7f2129b464fc9063d4930a5ec570fddd620b115f6e86d56b61a2aa0f724e,
L 0x60ae9164d62c8a63b3d38e6fba5887e9664ccff1312684d8168288d9c1682c48f79ec089f071afe4d2700dd3e970ff71a8de4711df420752b62dbe69fb52b5f4a8e9245c75af02bea58675db354f25bcc2197dfa6014a36893c7fb9b5abaa603390cbd5ee2103006,
L 0x60ae9164d63dca18868fb85a04401a431582f3048abd6fa90c90f51912a2ecf60315f7f2bc8bd4f2f8bd0326f97e42d0bee72e24df42f16396437d1c4152b6de8e0f6852c3fd02f34a94d0df3b016bbd1231710d1c61bd0acb0af9abf445a0d9690ce6b6e2103006,
B 3 (B 0 (BL 3 (P 3 0x42ac9ce384d215c166 0x42ac9ce3847255408e) 0x42ac9ce3847255c18e) (B 2 (P 3 0x42ac9ce3853257c08e 0x42ac9ce384f257417e) (P 3 0x42ac9ce384d256c08e 0x42ac74e384b256417e))) (P 0 0x60c3672aba1a59f2f5b1c476e84815529e5672fbe2520446471b08fa3e7ff87d4d5318f881630df5a78920aea9dbc3b662ad0fcdc9b93727e8fbade90194bbe6b6a4099201a3bdf3aae0b8483de230e009dff0f86816ae4c41c944ce2de10b006 0x60c3670a1581bf56ed922ac08479364cf92383f107db3e742d81637f254e0303d3518b77b0b61cca717ea27730519383f61a136cde3e19d3a05f1b8ef667714ac62144f2822417af1d5226b96902bc06645a59366c4345956606df15d9ca24386fe3bd60b535486bf6293cc91ac5fab9a6b60226107006),
B 3 (B 2 (P 0 0x82695e8ce384d256c18f 0x42ac9ce3853257408e) (P 0 0x826dc38ce3847255408e 0x42ac9ce384d256c08e)) (LB 0 0x60c3672aba0caf74bd0e4fc0fc0fefba5d26f46df43359666282e0f7dc16c413d5286167c176e02c1d53892a63581cdc4f125132bbc2071b91b91d8ffbfa52c122ae9d3c141664f3434c1955458b51c0b741618c9f15501caa09a4728bf5fd0a61cc165ca610f006 (BL 1 (P 3 0x3176d6fa6be21614471547464987850a730138a8000982f6d577435156d21fb6220f82d7fdfc5e473afe40903a73129719a72bb9e66f6754d5a498cb021e709e2926e423f42260cb6288fa956f079de8993e18cefb0b05846d661c3c2107006 0x60c365b3551909fc0d4d5e0010f035d63be8bd32f63e5518f7e69521e49fbea23b443f00dcbf908ab4a8aaa1e6b58af6e5b96e5b96e760a2084922589d6950c75831024c06240491e39f6c9fedaca017609150e203fa0ff006) 0x3176f79f1369fdc6e2c5ecdc99fbbd5df090d043e7461b0930157a3eda492cd3aea06a0ffcbe5776369b86e82f0bd387199de95d9f7eb5cad2e76ebaf7a32bb13a383f1370987c952eb2d71fb9f899bb92d9f84508f483cdf8161cade103006)),
P 3 0xfa1873e3ddb2a57414d 0x8268648ce385325641d6,
LB 3 0x7d0dc9d658414d (LB 0 0x104d0c919c613c055 (P 1 0x42ac9ce3853256c08e 0x855939c656c115)),
BL 3 (BL 0 (BL 3 (BL 3 (B 0 (BL 3 (P 3 0x821b4 0x855521c619c065) 0x855521c619c065) (BL 3 (P 3 0x8d1b4 0x8556b9c61a4035) 0x8556b9c61a4035)) 0x8556b9c61940a5) 0x8556b9c61840a5) 0x7d0051d65b4115) 0x7d0821d658c14d,
BL 3 (BL 0 (BL 3 (BL 3 (B 0 (BL 3 (BL 3 (LB 3 0x8229c (LB 0 0x833b4 (BL 0 (P 2 0x8230c 0x855521c61a41dd) 0x855521c61a41dd))) 0x855521c619c065) 0x855521c619c065) (BL 3 (BL 3 (P 3 0x8d29c 0x855521c61ac0f5) 0x8556b9c61a4035) 0x8556b9c61a4035)) 0x8556b9c61940a5) 0x8556b9c61940a5) 0x7d01e9d65b40dd) 0x8556b9c657c0dd,
B 3 (LB 0 0x82314 (BL 3 (BL 3 (P 0 0x8f21c 0x8d21c) 0x8221c) 0x9b314)) (LB 1 0x855c59c61a40a5 (LB 1 0x855611c619c06d (BL 0 (B 0 (BL 1 (LB 0 0x8331c (B 0 (P 1 0x8229c 0x29aab73300a461a4325) (LB 2 0x855c59c61ac135 (LB 2 0x8556b9c61a4135 (P 3 0x8230c 0x855521c61a41dd))))) 0x821b4) (P 1 0x29ab118800a461ac135 0x821b4)) 0x7d01e9d65b4055))),
BL 3 (B 3 (B 0 (BL 3 (LB 0 0x8221c (P 3 0x821b4 0x83224)) 0x832a4) (BL 3 (B 0 (P 3 0x8f1b4 0x83224) (P 3 0x8d1b4 0x83224)) 0x832a4)) (LB 2 0x832a4 (LB 2 0x83224 (LB 2 0x83224 (LB 2 0x8331c (P 0 0xf49a6839d61a4035 0x104d0c699c65bc055)))))) 0xf49a6839d65b40dd,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q8:Row 8:=⟨B 0 (B 2 (B 3 (BL 0 (B 2 (LB 3 0x1f94a80c8d41f1d050341b08580d (BL 1 (B 0 (LB 3 0x1f94a7b9e1c38cf2d9738d3a6d5871b23aecc08181d (BL 1 (LB 0 0x352aaf383d438f1cd9e44996fd5b4b86e6afc9c211d1a72a4e418ef185ac6df160a75962e48bc8a501776bbf99acbcf01c345e096f51cc9cf22bf68339762429a2c97aaae997a44d5cb65b509f7eba2a3e91c23750b22c9b48192a118113006 (P 3 0x6a5350161f85a283ade866ade8c77680249aae82a271929b54e38b17c30cc09be77ac61473031ae3bdc9a973c0777746efc2a50a317e0f52b52b52b52b52b6cfb8d9f9b57673cc00edc2ef707301ccc1ae5fd0826717db55fb50dd576ee23d5fe87c4654e011719e 0x1fd6e0c9a959a0ad5b657b0d3b557371e90933466e2cb7741da671048192468888a5d54ac595cb2b5198a0895f777ca0914132ae89f2acf9140658989fca5652b29594aca566c0fcf0e708bd5dc8e41ffe9c49ad75bf4c7857996c33e7bc208bfff61822df00aadc7bc9a0941afea811b19e)) 0x1f94a7ae9268ccf52e197a3c39c35c53a80cc081825)) (P 3 0x1f94a9096e6e5e61527456c262ef3819b381bd17620a70085825 0x1fd6e1d9592cf62c479d80b7290ff6456e8a5294c7d66a5098d989871d9d60796503143890c40c20c7db8182bfa29bf5f08e080556128b1627f1b91b91b91b91b9371be21f2477a1f827517a9c5cb453bf03ab5923c981abd781f341a56f80cc273198d1138e8e0117006)) 0x1f94a80c8d60f0487a2e5708580d)) (LB 1 0x214da7bfc44dac6d64179a2761e407d80d (LB 3 0x1f94a7a0de78b67527643a2761e407d80d (BL 0 (P 1 0x1fd6e1121c80eaac2fa15becc2eb82209c265ae0127335ab896c61dd9af26315d0f911d9981c59b089b4ba48631f1308b18c908302361322b8e6f8989fc382e7511ea2443bd7cc12858223497ca5cb650a7205c9dddcaee7f416a3634de91f833888ee39850bf0f1b4b212cdb1b2a811b006 0x1f94a79640d3c7586a02bc9960267d308381d) 0x214a53942e82fe2da1f35008580d)))) 0x8515e3814ec5802060c5) (B 1 (B 0 (P 3 0x214a52fec2d857e5871425b0007f80d 0x485c632e5230b0844380001cb52dc588048a885053a658b9624c58e1b95338bca34e31e9507cb333d2371ecdcc41dffa81ad2edac7a681bd56aa17feebc07f845) (P 3 0x485bf10e122ed62db16a51a489d06e588d5de967306e9997186f1fc66ec1b93f1acaedbc5861c6a40f014ac1bb129452af91c1b906fe7c67c0837206e59d70d6bbaf06e42f57c081845 0x485bd2e89232eb97cd658fc4b04bafb19b0e219338860a11b4551808181d)) (BL 0 (LB 3 0x214a52fc1f2a2e98d0341c07d80d (BL 1 (BL 0 (LB 3 0x4289a038374920e6acc9dbbd76588960cf046fcf34cec8dac2112b083825 (BL 1 (P 0 0x1fd6e0a56fc5fbac44fca2ae7bfc13f9a58c94172b8c051cee0c0e91244bcfa0af17d43176af052fff513f93137ba37fb4d51ec8765ea13c5c339b69ffd7938f291756b94a332bb8ef789611e631da11a3a88ed384ee5f7d7969a18a284b4518113006 0x214a53b6839fe466666350087825) 0x4289ea3d6f578ee1df9a79bc0d4fe68ca09018b01bd442a0705294021f1c08784d)) 0x214a5355aaabb23849305807d80d) 0x214a52fdd80b63b899135807d80d)) 0x24bc53478ae236cec2de7ba34081815))) (B 1 (BL 0 (B 2 (B 3 (BL 0 (BL 2 (BL 3 (P 0 0x1fd6e1d9592cf62d7582fc92a7ddab97e3fd57234cb8c13dd13d5544691c936356647df807b55ecd396a7d0e1080922e7ab85dfb2cb6cf1704753da055f136962c44f3593ec5a0f41fa82c7babedd40d893bd6b12af39ddfbb61b6cdc071c9c34f6ebca02151ae011b006 0x214a53b68380e26666635008781d) 0x214a53385fef340832e35808281d) 0x214a5336aa60c68907535808280d) 0x214a531b1bfc4f139ba55807d80d) (BL 1 (BL 0 (P 3 0x24bc52fbdd945018d0335808381d 0x24a299da93613bc481ae7578f1e654d08481d) 0x24bc535dc97322291e255cfc208080d) 0x24bc53200c51196a00335807e80d)) (B 1 (BL 0 (P 2 0x485a288d122dbdcee46f541da5706fc1e7084e294006e69f7a4dd225c3c47726e627429586e5b9955c06380097edd5bedb91ed930082845 0x24a29a281ebb440ae4a521301f5def53f651508481d) 0x485abd21522dcbad491bb17c27c8d21e32f56cdc94e362302758f4c73bababababd243363e1411489a655f6079845) (BL 3 (BL 0 (P 3 0x24bc52fd94dba25a90335808381d 0x24a29a29d16f03fb35277578f1e654d08481d) 0x485a3578922dcba4d8cbbb95ee77a9ddd5f579ba5343a41c57d42288bd3a6e78f4b95f03076aeb89079f62b8de675cda079845) 0x24a299c6ca2eea19fea1131b55914b2e7ac1508481d))) 0x485a2ab4522e7f1379cc9587411586b4d6f01206a8596af371b20dc651c682ddc9b96e5d26d7d3c0ee46e5b96e5b97085aaf133b607c8ad) (B 3 (BL 0 (B 3 (BL 3 (BL 0 (BL 3 (BL 3 (P 0 0x6a5350161f90a5fcc6bb86cf7d56972e6160aaf14bf8de199e2c39f8a9fe29401aa3b91793c3c80ff4593d3047aa223ee015631ad159bd2e2d5384a2b26b4369a2b3c5a3664cc2b82d5e1ba7ea0fd5e1ebc5ad50c2fea9c87db677bcf1810f006 0x214a53b6a282e266666350087825) 0x214a53540f103692559358082825) 0x214a531afb43a43f52e41c08381d) 0x214a531b1bfc68ea9ba55807d80d) 0x214a5321c55115dc70335807e80d) (P 0 0x485a312a122e17ca40029589ffe4e4279f8dc2c4df87b003749d8d563890b7b058480bf887a2c270406ad771d25988627d812d930082845 0x485a5176d22de9be1d1bac510bae5cbd7463cbb09f8be3e113cff98d3a0bac3a1dab5b848bafc3b2fcf056807d845)) 0x485a243e92328904e9fd79cbf6d577aaabb3c7c18878a9d7d8d8d4abf2bea848944b391712a4ad8af06e507238464b0f471b96e391cdcae00c07f82d) (BL 0 (LB 1 0x485b8115122e784add01c6ea740a56217cb53d354014af12d3304e797cd780865cccd2459a3ef4dc6e50dc00c507674874d4157f407e845 (P 0 0x485a6f9c522f09cbdc2b82b20038e66819c0bc1c74ae8e111551a39e1ba7da5e401148c5fe865c805aa90fcd223ed24c082845 0x485ac397122decc94aebababc73c6c9bc84f4babac00c713e6fb348bac1bfb730c1aca1be8da85459859a6807d845)) 0x485ac397123c2fa38a999b96e5b97576b6ec9f9739303db981e0a4002591f726e5b96e624429a44b656dc9b96e5ba0be08cc092ec08082d)))) (BL 2 (P 3 0x214a5310129a7c57c354e588127c59a8ab06f815 0x90b62686a48ea03603e03683f83683e00020cd) 0x90b662d1a45da03683f03783f03603c8002075),
B 3 (B 0 (B 3 (LB 3 0x1f41f7d30c2d215d95effccff081815 (P 0 0x352aaf385fd644e9e99c89420ca1d7318b120014f5ecd7468cc48ca850a1af54413201eba7ba37dedc6497271e47ab4c9ab68aec4c026ad4012b0dddc480a5f572ec7c314cd88923bb7b07cf32507529bd8f211f8ef161f4f329e112b4810286e785ec7610b006 0x1351d01d78ebc87e8a4d7821e1583771a61e05d870ce16b08380d)) (LB 0 0x352aaf3843037f14f18532aed24080eb28fc70aa4f3e248eaf5383dcf8e11f72458fdd2a329b3494537a677f0847c7aed2f7be99989e7fb02204fa1e6a6ac44e2c9817a7e99769aae4604ae412e4353f773b559260bdcc39770a31aae10b006 (LB 2 0x3f1875886b4ab96bde64e249563fe578222f67b91cbfc049ea38fec9c798b8003ed8c08181d (P 1 0xc5c64c1429e93009bcde9a14dda5e7bc5de6a46496c08181d 0xc5c6f8582a2e942a335eec47d43cb2204371a1b386c08181d)))) (LB 3 0x428a3891274c95d7a375313fb3a4bc69daa965aa83a8fe03c1bb5e79d813c4313b9ffbd42c63a0fe3a13a1b91b9371e556d61b91b91b91bb27581e2e7b307982d (BL 0 (B 2 (B 3 (P 0 0x1f94a7dd8bf4f52bdba253f10aecc1fd2854e16c07b80d 0xc5b983082a137bee5168d51f926e638f3e2cbd2b86407f81d) (LB 1 0x428cb49a9f5616e99fa115361a94932376c532e9dda2c4206ebc083e6ad8085825 (P 0 0xc5c8fd242a6b4f0f6eeb87b58f4326e31e69ef1ebe235007b825 0x134969266007bb6f015ac41100089d021d407f81d))) (B 1 (BL 0 (BL 2 (B 3 (P 0 0xc5c4f38c2974f3079dcd3ea0083c8d63ff72fb8807f825 0xc5c2427c29895bdc9bf3ea439e1a9fb4f22ca212afc28af3407b825) (LB 1 0xc5badb902b6311ad3b928a8d3ce53d00b9037221f81569a6808384d (P 0 0xc5ba2f4c292c13b5fa2ef61874b17b990bde31ec4593fd6ad91807f84d 0x3dc7530a32d945996666640c081bbd))) 0x3dc7530a0defa95c159c80000021d40839e5) 0x134969266007bbc8e91deb6d4573feb00ddbb807f81d) (BL 3 (BL 0 (BL 3 (BL 3 (P 0 0xc5c4f38c29b165765cb274da707b3494d9a4ec6be6c07f84d 0xc5c2eec02ae825c6dbcafb164665adfd87f9ee24e6c07b84d) 0xc5c03db02bc71777836bb97fca0794367e20305a27c6050cc41008384d) 0x3dc7530a0e862d06ea6a921407db2d) 0x134969266007bb6f0a81658e0000008bed407f81d) 0x214a531f8548213d4c2f97af807780d))) 0xd05c1dc02968ba838d1b9ae7b92aa49e2c6471545f3dd607980d))) (B 0 (B 1 (B 3 (BL 0 (BL 3 (BL 3 (P 0 0x1fd6dde30d06ea2d7d72ee2517d8e7c760323e7bc4d8fe44006f764be056cbaea80fd4d16ce7e78872bea0a87876d2bbeb6059b7450e326b09d1894fd8380986bec47807eaa966f2770c355b60322f92bb0cfcb2fc12b5ed8125006 0x1fd6e13656148facd48959860f48f8237993cef8d51603db900549617f69876207ff370d32b8d224ec81ba56aa78e13870476e5b96e5b96e770e87297e8a30603725d43bfc3acd2f3de79e3f945ffdea903b5ba3cc8764ad8117006) 0x8516ef97eec5c01fe0bd) 0x428a3dae5f4935892dfd0dc81bf75c01ba741a2740fdfdfb4cbc20f086a2e806f503969a03778b781b9087674a06e41b906e41b90d82b6969a3cb7f91c1b9073e1dd06e42f58407f845) 0x214a533aa7242efe83567baf8081815) (B 0 (BL 1 (P 3 0x24bc530b44f0b4294bbb57b0007f80d 0x485c7d0552309f33772403c531bfde89a97d5dda0794cd03470d45527e011089ed4ea35be382bf0dc7b836b425fa11cb9c37671307e38e8c05fcc7750204d29d80a007f845) 0x214a52fec2869ff37b71edb0007f80d) (P 1 0x485c5edfd22e710a2a4b56e8e26afc9ed01e5b75994bf7328a4f1b9238dc4922a3e2cfff9b6095bd3c18d1e41b92091ae2316e41bb5e6371e471b92e7b4081845 0x485c31a7922e10e7c475c17619de524007bfeb91c199e8ec9e7d89242d0376df34116a2f6b1051adcd31ba0c115019340dc82869d7c06e40e8995603720806f7a81b906e3f91c0dc82fc60081845))) (P 0 0x381092124dc01999f6170dd3f6ebcee0589631431d81f07350a9c44790057191c1fcac7fd52fdaa1130cc9085174d35188d84cac59ca3268fd54c463f548cc44eb86513ab673b93d4dad5d45e977bb9a7f5fb8d34c6e007baa6e86d6ef7b718c37e36a7610f006 0xd087db042a457fe5d0d3326e94d7159cdd61f688081815)) (P 1 0x90b6dfb6248ea03683f83683e83583e80020cd 0x214a53077751c359aad7e73f59b01570ab06f815)),
B 3 (BL 0 (B 3 (LB 3 0x7a312a365b82063c5 (BL 0 (B 1 (BL 3 (BL 0 (LB 3 0x130e9fc9c93bd44f516e25945b03c001e62085825 (LB 0 0x46ee8e45813205428e (LB 2 0x349f94af7195d65734072cb978889e3c4ee11e51e90f043617b3ddd3e14436dfbff9ba650f4119f08d7809c4fe499eca62f5cdc9b93726e4ecd87641e8d8278efd1d062b5d036c70df9e656a15c4c2bb6103329efc93fdb8e95a4faae113006 (BL 1 (LB 0 0x349f94af880b289d2295bd7e34b38c247cf4af0877cb5845a180b305265a6b8166fe8bddae88a32611dbdd5ed786d0452c1e23cfb9e2437d6fedcbcb56d06fecdb619ebe8b0fd0c8e07a25c69cfe3ae4be72e9936797aab94a0c1d8ec81e4f3e350b937411319e (P 2 0x349f94af6af5fe8c4b10cd63eb6af5b9e6e06dc033febb51b78880d8bfd4698948f435f3eeb647332206e464b2be074c6d4930d7166baea2e327766c9e9bf8b1d42c8ccf03f2001ab4f99311a6894eea1ba039378850e162ffed275f8e4287d1523485bba7cba1413ef9a5c9edc1871218de8ae5bf29c0a3424cc10b3ce 0xf461e62bf6a1fc3f012d13cd8c51ceca330b5263b1cc3acc2528d51d68daa87e39d541f7003e95bd5e112eec589573039e05c3d6)) 0x349f94af7125421da1c087687022b1745215bb54856ed52260e4d992c63664b18d94e5312baf304aebcc129ffc02a7c8f0a9f23c28e2312e2f5ca5e817297a05ca5e9823ed7608fb5d823ed773f895a1fe25687f8959b9e8dd6ffa375bfe8dd50abd6f70af5bdc2bd6d943e11319e)))) 0x349f94af6cc6efc6fccaba635de93fd6ad13d77c52b347ce9afa43b65765b1debac08800bc2c1b3b9a1b1cd1113ca7607587ef1a54b71b91b91b91b91b928a04872dd1ed5f04cd0dde5adbd391c5c36f14e13e4230b14592c95380d020d214738710fa6811b006) 0x7f5b76fb4dcd14b3dbdf625bd39e6ae16eb4cbefa6b4db3b208057adf9cf8bcee5eb81a3f4b031070befb7803534d82b1e6447c326b77b3c121afce09523b44c40f54c6c01bce5fac2ea479a01881b7dd072b7e83d3b9fd70a1efe23c4086aa6508f1ce642404295852b0a5614ac29585affc530cc8c277c0c6eafd58eb88fde6a246b7beebb32f7f7dc8a1348e6f04d2bcaae13c8eefe6e712c4a8c7c1318f3172bb324932cc2c09e27e415096c55d229ddbf10b2ce11702e) (P 0 0x349f94afa4f93c51eeb40498c84eb8fe1e8fb6ae1188b947494b454aff03445d7be339f78033cac1e730d875ec6a04ffc46d947943be68b875d33aa4136c050a1b9d68bc6d3513229ff13c5b7192d18fbe833ee84dc69ef5a8dd00fd8ab01341b19fff84f4cb1948a909b03af48a84547e1d633f987edf9575b9cfda1c1927306e0186d424f6c3f305c10b3de 0x349f94af6f1aeb14f663573b76946cc48b5ecec491eb99ddb2fc60407f72ddde3d84500ead73759c0e6a34379c86fd2c5744b0f4fae4c12d89fca5652b29594aca5664926569f710f6e7255a456e1290cbbbf7cf86ed3f370d2aa09fee7852bca249a665e6fc46e3eabb43011b006)) 0x1fd6e1121c80eaadc67c2b4e78a474231659f25bd3c3008886ad9e3da8e8d7957d1da6be17fc8932dd37cba32fc70bbba302163f6e6146c14b752b52b52b52b52b6e3bcd4048f4145b10f9edbae89dc5553250a359658643197dd1c56d6b8525a73cfd8047a9876107006)) (B 0 (B 2 (P 3 0x1a3afd8d21df4e041ed7c0b336aa5e121f9fa3a045ac1430177a5909f5dd45b686b9ceff5d846545e7647cc76c66f602f952200848c01e204e51c52329a54c4149664208451f5bd2424ae2555489130e81936db91a4f0daab9e9a22e6b13f81b90372074e35fe2aba554a2dffcb2a598e313349e0375ff648cd3022c089243773edc0a61854de2130ccad0e6e3360f801d34b121c36c254ccad37389bc271a04cb582b26812e7baddcec83082fc7b8fc5bab08ce11b02e 0x7f5b719ac1e296b34dc753bc77ac3e42eac471009782664889061b03f40b3b04601ff4e076549a7f5489b24d4652bfdb938dadb9cc1caa1cd12387ac168254ed5739b48fb3627f965f3d623e720271cfec597469a1bb06181238bd9228fc87c9381b903720769fd3baa7cdfa06e40dc82c3464616ccd717a1274041cc6de4d80942c77caf7da97526d2a8014a00fb7516a5c89f060a88989320dc2cb00392d9eb130fc13fed83422c90e32299508240ba6bb59ba6ece11b02e) (B 1 (P 0 0x1fd6db20aa47d8ad335d666f9666f98b28af5502f5502fef8b551bb551bb469f0ff2f4ff2f4f3e0b3a05f3a05ecdf92a2b6077dcc77dcc77f3ec65f4c65f4c6638e2af4e2af4e2a37430bf430bf4308ac0804c0804c060ed812b007 0x1fd6e026a6413a2f2e2b368c62ca4502b192600f39d97352fd414d95aa5dd53d00b18cb6d7a1380e43d9dd9b37fc4088e12557a589fcdc9b93726e4dcb6ef047f4f3d9dd25b2633c3a41bc753b411ac2b7412aa17181473ed13bc63e275580ae113006) (BL 0 (P 3 0x1fd6de4fb9c1d92cefbb46c549d0beff18c97e65ef3aa763a0379287dd166cdeb17bc6e7acc07504376bb04dbc204999a9117eb452dceb401375e04e776d18d53f131afac3a6600f4a565b4c1f33fabbf8a80e7670de3d2be3d4074cbe0266ae11b106 0x1fd6de4fb9c1d92cc11099f4932dcae61d34766a61591d25ff659467f7470f37793cfd0b2dc6db6909fc72ae879de61a80104c4afb03157acebd33c52dca80be52a1dacca8fe88b941427491a6ea62ea377f41ffb20017e355abdaf34dee53c953906449e79fa8a7fafe7b76a0203e11b106) 0x1fd6de4fb9c1d92c5b4a62cb070bb86b2ad9a7bbdd971f34910b284107b56a9e5e19d7000e1dfd1d6339be32d988176207e167b452dcdc9b93726e4dca8a9e083b21483c906f0ebfcd1dd1d9ddb864d2240e1166e1aefdf5c818ff868a31c8ae11b106))) (P 2 0x1fd6e1121c80eaadb3f030a62790c1afa0ddc7f0c75b3171ac77895de7b4da72ad2e6afdc83aca1101a3a7e4339a6a807b826a199e4bd2c14b752b52b52b52b52b65d93ae2fbd0e938b8efa530028dbec8aa18683e30aad96a42d2dd3f0cab700b874ccf1f50e76107006 0x214a533b9c7022ab98a11b083815))) 0x428b245b074924a14e415289a01b901b901b901b9f65701b9376f6a9e7d4e01b90371fe470c294abcbed4546ad9bb14ac01b901b901b901b901b901b93ca5bfc11bde038f729df14a0f9f7312fcf4d10758ad) (BL 0 (B 1 (B 3 (BL 0 (BL 3 (BL 3 (LB 0 0x1fd6df3b300189adc4aa472bf68f691fad8bc38ca157f4865abc669b5de842ab6b218c7ff31a2a41aa09b3399fb2f67846f05568c856da6fb81654861004e53f11c7bf0f0353246d539173f804a11e3bdda731d5faaa944d811f006 (P 3 0x1fd6e13656148facd3a2532223d67499e1159c373463c64fdb96db6a1c04dffc64713be766f493a26bb1c12a4d92f2f70cf36ba5c11e95d2ba574ae95ee385be68cf0d3b285ca0216cdc61cddb9652d8feb9b53466a7fd649e3f5c3d7e06e8a0117006 0x214a532d544998c0150541af808781d)) 0x214a5342bcbe8823c2e41c07f80d) 0x214a537f0d0518ad92e41c07f80d) 0x214a5327543e4f5604a414083815) (B 0 (BL 1 (P 3 0x24bc530d7686aec6f205d7b0007f80d 0x485b3e545231cd9ddf100001dc49a818c302ac00498404e8037831b03ee0a46fb68159636fe45900009d0b5a371fb27b003cad3a7980794cb711e0dd90588b33e9a007f845) 0x24bc5329707835aa07567bb0007f80d) (BL 1 (P 3 0x485b35b7523138170f2e55b702ed850e7c38fc7ee8c59e20b3408381d 0x24a299751ec636945f59aa07480d) 0x485a2f02d232a6747883bae6117b5426c32cb23fcbcef8f565f006eb5c96022da808381d))) (BL 0 (BL 2 (BL 3 (LB 0 0x1fd6df3b300189ad1baa3a7cf49c770694620fb0b376769dedd9460fbf41e5b4542932c9a2669b042db5ccf667cc6b7c06ef845258f4db8469b6db912a9ef6dc2efd91f5ca04fd91e801352c58b5cffe8db18c6c408d954d811f006 (BL 2 (P 3 0x1fd6def2bcda3faf0015be274c9cfabbe70e630b5b95f7886711dc3a75674c2c9805c57c0ab590fa2654c349929837a0cf5699a51bbe95d2ba574ae95ee299c87a87bfeab01ade91168639a5a73196cf385b6199ce403d41ee16bfd120de24a011b006 0x3dc75309b7b105a49c8e40006e61dc087b2d) 0x3dc7530a0b28f26dd3b3521b0859e5)) 0x3dba678994a8aa807b719deaa4adbe2b22d8983e2b07fa15) 0x214a53258f4ccf0832e41c081815) 0x214a531c9894afb97ea61b083815)) 0x90b58b7ca48ea03684083683f83583e8002075),
B 3 (B 0 (BL 3 (P 3 0x349d5aeabb19007b5b76ea3037eb52ad88bbb0963b59d3dbdf0d44a33c65bb77eac4aca4035ff3da4c3f46d735ab776c4203511483f8a1b962f71397b1d349b28cb72d1d46d099974435a69987010f006 0x3d189519b4c3b28cbdd4cd884a255533a4e203f083b35) 0x130e9fc66be7ba6581bdc073432031be04bfa23bbe8f083815) (BL 3 (P 3 0x3d18951a16a4a277dbb6d8e48bc77fd1ed1c5be07daad 0x1fd6dcf796c739adeac267b390347a9904fe3b6419c764541f00ee34eb6d748b6cbf11f944302df54dc10a6063c65873825cdfe2e9bfc7495deb37783d1d7aebcafc2584f2ae56391198da5524070096e62fd1c4bd9862bb5b973facee9885ac107006) 0x1fd6dc66b078a5ad2e3571b9b9b7ecfd270e50c3e849050576f98dc21af9716d1530291c993d9d18c0cbbe7507199e02ebef02e2b09ca19ebedd3471a567600c0c314d17cb0c395d5e5c225f058be3bdf3ec8adf06194e11f219a87b1439fbaa10b006)) (B 0 (P 1 0x3810c18d623063c6b401b2503b1fb1d62cb2d8206a4fb2bc46d7a6d287640230269080775552d7b9e56070851534f456d7b4c15230070ebba66efe423c877fcf83c0e0b4a9037404cc12616cc629286d8b26bd21647073f554497e13816aebfdb9bdc8baccc5e141b14ad4db3eeee19b3604b5f77781717f675ce10b006 0x130e9fc9c93bbc4a864a1b69396669ee1d85c7083815) (B 1 (BL 3 (P 0 0x1fd6df95bff2a62e6bcc2e55ac746d9782ded87004546fd5c9414619f2c73ced26a1fe6ff4a0a240f964a65351d6c2130f952a24c7268c4f886b3b3898437924326318598f2e8458a5f544b9e0e43df60f0a98d398a4283a6d8143a334e56490117006 0x3dba6789cde81335a007cd7b3f007f8d5) 0x4124a70a35a570dcdb010270ee719093ec310758d5) (P 0 0x1fd6de86101f50ae97dd4fa3e45720bac14d08d796f0e40042a0c9fd3913fb91378b35302abf57b7ee1f4300ff31171823ffc7c61d96f2ddaaaeda3a06b6ddab71cc205a2c8fbea7e1e08548e83f7dc70786b60ff700588c8117006 0x1fd6e0c9a959a0ae3c4864d6bb38a4dcc0a2b36eec9200e57a982ad6fa8957cf646e6e3810719109fad0eaa2a01ba5e7790b44237be5500544daa5a8b245fff5c29059d7dc5cf094410be26c4491552e1d1979fb66b98bcda7544c379ddd31ac0f7006))),
B 3 (B 0 (P 3 0x349f94af5d3d0fc2cbaa3f3db2d9c9abda9c06eaf1abe108a22bb0713f0d22ab8c2a40390659293f2c8951a8cde6461db4b1f8c8d4b71b91b91e23c71b92d37002dd7e5e6c22ad3bb1c21dfeb715bfa740d1befcf89194c684002b46fb07146dac33fd8a10b007 0x6a5350161f83728729f4228b8023715568575ff8499265d7e40cc7fb8e1eb682b1d0fb9c7aaf0ab5e0c05a995e6d57cd9e685fde96e706ddcd4c8e72d4532b1af4ef61be8d67561eea2484a3967d0176a0c3440565ec10f007) (B 3 (LB 3 0x349f94af81784d8fb51f5266b43fab48c429c228ac35fb18a9b1607cf78dbac6b5019de87dc0d2a95452fb54a0f1353ed17eee2fb2c6166b21ea9d388df73c52764158ddf0988e85cb98a4476fb0b7c0012cd2eff48498f343c15da747b712d150c1f96a2542ae049f4209c0ff006 (P 0 0x3d189519b15af224f4d5537221f3fbeaa58924a6be3be2d40a207baad 0x6a5350161f9d77cdfcc9e959c7647c0179436f691fe3a0c72add3d6604225f01c07c581e1eae178e8941a02c3cbbe265244e70b469bc2c3fd617631687655e07a61a09effddf74b105cfc84e7bf04f58f3f2db89104bc3318b03c12bbac0ff006)) (LB 0 0x1fd6d8dd110d88af0e764eae0043ebc18009fee88c366ba4af6ab21a77c1c7b40ef50bdc25292e23894a9ce8a98c9f749ef476e928b9cc3d1363e0e38196ec12ad53d7e4c8b119fe91cb73d2ae31194dd3bf5be58f93506ea10f006 (P 2 0x1fd6dc1e3d515baed7f687ee4b763eb0a68ccedc49c3dfbf8a9c40bf9faf80daff3b4404cd08ed6ba9a24766d19d9c7c1a311344b0a8836801322997ef9551004e10f02bf438d0c9f28173d1c93252981ccb371029677bf856dd4dea80fd5490107006 0x9f3257e93188f89796f205c296954f58305d8706284d7d2bceb18381de7c7f7bbd652206a723e0542ff892add4f2c053e2d8ee551044ea9f9d47e90e66287dcd770957930a86b60a1568a196c54ca59402ca2d22a198a33473e78f182e4ec54a17ac103006)))) (B 0 (P 1 0x6ffc4f27e782a8be4090ec161146d6b1e19da3b71ca6d2afaf0c8921c7610382444384550f9e96527a603cc7dc2ef3aef0790a01b249f55371446166ac6ef16fd90116803d5174148dec9e865a804d17065436bb97ddd6a7a88ea9c897f04f9f3208322645b68d8cc0dce4235283c2da1b121b0c103007 0x1fd6dd76604bfb2c716d40f37e40b6099a78911a21b33cf9411c79034f7a3f41048807305deedc69e21c1b0d752e03effdf840822b8bd86e2c90c2a653deefc44fd39351cbd435fd09e525a657cabf4d1e113006) (BL 2 (B 1 (BL 0 (P 3 0x1fd6dd2ded24b12e059e794539ae8634138115a4707e28e384040e4f4175a14536902392a676c9ee3cb62cb478d959b6b316ba950979e2fae67b1edd6f6cea728d4f4c619db187442d78a1df0d393b1406117006 0x9f32600c20070e0faf3ad23202244276102832c504821e0c5a3b9f960c36e8e59d93805e8a0962687c876aff9db9f24473c2ff3c3d71ab75a7dd8b549f66389409f63b1a28d9411aba414527002810a7e1f48b269a4d207e0bbce117006) 0x3dba6789e9d95a1c69a38f50d803d6501a9c07f8d5) (P 0 0x1fd6ddbed373452e7d48c3c51a4baf74fe8c688a552c32e095624c1e3e739e47647606ae27e7d0a7dae6c4104c55ee02ff3d2672e76b73ea5ab1f05c8c61b03d52b32a913f4214100ac7d34f253279d9e09c6a741e45c1dce11f006 0x3dba6789bdf317b00d8102f90fced40838d5)) 0x214a52f57f9ca33a2f36bf47341a071815)),
B 3 (P 0 0x349f35b95b30cd42844b7c854133b1bf8aab230a0f72e17485a0568b42d32883e2c4a32f3597a6ee17de9116b82076e5b96fa656e73d3011c49fcf01ff8f39a97680f8160741415a20798c15d27dd99609e5425bfa11b007 0x610922d04f54f954327056c51144904e7f5d10bb593f7b1623ccdae72d9732807ea36a511485d1ec49b6469ec0c10f17dbe3918e89ed00a2f5d8afe0a352b6e3bf68f0971b2a7a2f40edd0ace704f81d691fe739c77bc07862dc69c558d47b56ed59761ed410f007) (B 0 (LB 1 0x68ebf63487834d52dda064cafc219980a473ca8783642cad309bb5bd9a1beea0ec684b22c02b5b0a1d37f11620ee399a217081ea69e7a5f0b695e6f8ed02e83d2de708c1c845e972995df99088e8ac2b1d50e2ceb416500a8ca14c4e7c2117007 (LB 0 0x349f35b944daa4f20fb77edc67e942019e77f49094b0e58ac6ef8f45682d22a99a5961282dcafb712d082045e3ee287f808d925a22483b6ee81adc98b340b911f14ca37e2954ec5cf6b99978424125007 (B 2 (B 3 (LB 0 0x3d180b4ae6b0e836cff8523a4d765509d86c410c09b1240afb7f23fdfcf72264512fe862835e0e42f7 (B 2 (LB 3 0xf4602d2c29a31ae6badda99f62815b2974917d4709f7363298e65e77f2ee6183833e0ec1f7 (P 1 0x3d180b4aed9d898eca5852ec9f0037be5ee4ac94a6b73bf7298ac248dc7a1e834c6e1362833e0e40e7 0xf4602d2bf9663e2e44ecdbd01e91c4d600c08860e9c0f3b1d8b250e71973a1f0833e0ec0e7)) (LB 1 0x349d5aea9d66b2d96cb65c4b07e3f1f8fc7e92608c4623118554457abd5eaf47b080e070381a3bef8f427bf1f8fc7e3f2aff1f8fc7e3f2051188c4623117f98fc7e3f1f8fb555eaf57abd5c9224117007 (LB 3 0xf4602d2bf966e2096737d538535c43945c9109f34120554587822834d40ae0f0833e0ec0e7 (P 0 0x3d180b4a0390c1a6881196bf5a1d4136b7f908ed6bb53f8b4b505da5b7871d9f2425b3fcf08f989a6cb09003f2e0d200bc5963838e0dc0e7 0xf4602d280cdd803b468fe1dbd6d36165a7f156a4bc2562bb216f06f539b2dc6d17ff05fbcda69272bb02340c156c38836e0dc0e7))))) (LB 1 0x46eb8e4582d20dc247 (B 0 (P 3 0x46eb8e4582b20d4257 0xf4602d2be5886c598f10a0f1b8259d23bce6d82cc6b86e27a3eaaa549fbe75f0835e0dc1f7) (B 3 (P 0 0x46eb8e4582d20dc2b7 0xf4602d2822cba4443a6169878e5855f4abb1b1ef553710b5a82d11ae080f1d2cf5bb7b605a9440d836e0e40e7) (BL 1 (P 0 0xf4602d2808f8c890298a7d5ee31aa896e42bbab3f0f219b7a7f4db1975634475b8d17c323010590c964c16a7858db8836e0d40e7 0xf4602d2806629551bcc9d401b73f01a394859a0d0901da440bbaec849abc61c048fdb45fbe1231a32b65cae51871b8836e0dc0e7) 0xf4602d2bf395dfae0b7ba7e2ac612f2905676749b7277c8edd18c651fa72ef70833e0e40e7))))) (B 1 (P 0 0x34948b9529757205957d474e2fd97a50046247ebada827ad5762395f7f9ea7f826d8fe79bce19c7a263e9116ba09937af252812c6b5f52b52b52b52b52b55bc6c0f12684ff04435df5b84bbb1e137975e80e62a83b2780ce8d2cac233e0155afccab077c11f007 0x349f94af75097b96f3dc2c0a679386f7847a22b9e7e58102e33fd0758bc77814a96b04429b895b08cf83d234154e210ab835e645166f90db451e6c25d9a47aea075c11ef215b08b9c7feb7558f9810c7cf30f6357404d04f1b909d109e483cf8a5e19a7a11f007) (P 3 0x3d180b4ae93ea194abeab65aafedcaf4fd77184a190e8de3825163797624a93834fcc6e2833e0e42ff 0x16201191e924582b24cc3e6))))) (BL 2 (P 1 0x68ebf634879284bc96ef4df6d7027ad8b735ccc096c04d35bd55d749aa8d86a09342c8caa6685bdf63978db7689a6eb2396aee03bd19eb7a8bb311f786dcbea802235b282b0c379c922912b30268caec9a01a2603704c03513a17fa19a410f007 0x34948b9539b24a7fe2be3c78d1f0a6d1e2d5998332833d939cdc78fc8125866c8029b7831d2fb628067f19ed725787ccca3a0945fa447969a5c37486c2b65fb9cbb9739527c0d9fcb08d17fa97f90f12fc772db497758bb8be857f997ee1a911110516d410b007) 0x6a5350161f96071a24424611091e45944fa9e791ce2b9b0c5eaca20edf77be318aef384568fbb454eeb2d260ea6094fcc40315bef97c28a27da82e598402733c02d5e7e801f6f12b857068ff08318bb34388a0faff88ddf9c577985ddd5884ffefa811fe6ad28387f6676edb55ee4ba33998151147d0d82af5ddad4582a887661177af2b8a4a14e6b358ca040d9ffa0e631610f007)),
B 0 (BL 3 (P 3 0x349f35b959300f4f46b21c17f058929cacfb938378cfb1e352c885ce4755fd7a8ff7b3d48ff34269c97faa0bb1e052d2ad0fe95d3890f4c188ea26a9a329f73b329585fb96f6997ee7098f21a4ef20be34e5d1dc7d23fd49c6c1be7c2125007 0x3494ea8b457e6b2bb890bfcc727602de39127b99b6308f6d0233efdcffbde2935fac901cc3549d77dba89bf19b4404d3a04b12c4b1887f31ef53df244f7fef3180e84f8576525b1adebad37708edcf6aa84db015fa125007) 0x6a0dc2d1af8c867cb475ae936d5e550f3817ec6666865c598908d5624f65bb752845b1ff557fe616fb5e1b80e19b4404b4a0e092c4b1e2edb6041df6ea646f273a108f6f5574e1bc8134e787d602c1db746280524dfa11b007) (BL 3 (P 3 0x611df7012147e8c0f07a6776ecbfb3d0f7e714954fa556ecf54eb5b6b58cbbfb992240be87daaf5c7f4e516c4c3e71cce5b96e68b9869f9946af7f940b3b351a972f94dd4554b9f9076e0b1a56a5faf96ddbcebff0f811b007 0x6a0db8278b696633e86e402c62a66f5427999c1069c45a50093251370db64cc94ba3d1af5a209977c3fbb9b39c3e6db6f2ed6e5b96e626e85c0f78db261b170caf2f287273702df24bd742b47196f7776da56ff4d8f811b007) 0x1fd6de86101f50ad732a7d9707563a8cf6ecf3156a8104e63c41d1fd17b80ded802cd2fd2259437e1b1e4177b9f22ca3f7d276ddacf17b2e85d6803e66012f35c2ac97086fe6e3dd38550c563a3e235f27c2cf836603b371fc685ea8350d39936d4665ec8d0c5e89fd74c9a9fa9e5010b007),
LB 3 0x1830d96cd5418474a50afa983effb12c301e53a0a45f1d2f9ff70d25330bac0f1ba5a9e03c2175d663be328d63a118e711d7907d38a6f23696e5e912f1deed696034957caad4093691f055e7d5447baa1bce9a3d95554962ab5a1f967a6782f826bd7260701f4e45eb49935f932fbd8566d078a330bf4e1e8310d23a393f8ab971b60ca55b58946656f2593a6cd86c2aed3b648286d6a47ad8b80f0d96c11302f (LB 0 0x3494ea8b609896f6bd251da17e9f31b297cce320f959d3ec17fa6ab9d7dea920e1686b4a901d37951ae0fc0998ae76e5b96e5b96e6ae23b2f3bb220a5d9d34d2e2a97e572bbb769d0fedd52a2bb368433777d67b08125007 (P 1 0xc414b97fa6bf6e284c71a698d6704ce4870735b3b1c5fe41dc4d181128432595c63ec67683b3f5236d47eabbee1d36b88bbd362be95df00777a2d4e4d961930c20a1276441bb3f720b8a60de2382e59dda48cc494db3b34717b8268fa32c011f007 0x60c3671004d13209092975a9c817be07592288678bebc09dc1080d2189524835193f399b24df6a42f9c1c9eb103e779d4a45f293aefab0309eea86cf507c3ed1af0aea7a794648a4ec005ca7a65acfa6193e9f9362f811b007)),
B 3 (BL 0 (BL 3 (P 3 0x8272a588e383d213c167 0x826dc368e3837212c167) 0x46ee0e45837253408f) 0x60c7050ee596ff23a4b6b8db3f28dbbf1d0c5f06706e4d74bfd7b21378551fdb096028f12ccdae6d9afe4634a19a6c941e16745f77275727de70fac61c1430fe28eeaf29353b216a307b770c76c347e3ae08feeb271610b007) (LB 0 0x3494ea8b4c0e483b23af3ebd6f86c70e32d95206b4b6a14ceb87d8464fd3804d0b09d5772b95999eb7d5f60b5fe682287b3e043f58af52b52b52b52b52b61cf23fd73ccaf0230dca16ef088822b7be105ee3bbe3f9d31ce8c1bd0f7e2cb254cabf7a70a6125007 (B 1 (P 3 0x6109dc2b58e6d494168cf98c1a0278333f5f6b179fee02bbb2a0327d4d35c3756b0ccadfd355fc4391e1a4821e0b6681f8c634f49d6713f4ae95e1c7bb6bb69c062b4cd7096b88f46a60ebc4bee39d1302b32f00e30e5ff2a87b1e116c011f007 0x6a0dcdf28743a1bbe2f2c94df6cb02688d69da6cdc44359a5bbe29616b272ae9d7e4cd6f0312329d475bd135d8402084b20df627c361f28bd3b0f8730ae3f5be9081fe70fa7fb69d948feed1654cefcdacc78165e6f811f007) (P 0 0x3d180b4a10ec159e2b2238deee34eb84685462f7c061b8c08eb7998d4a5c134d8e5d4f462afeb2401c4a12563c3e91ed3399bd03be12c3ef 0x611eb09784b2157ff38b55dda6577437223bdb0e24f5ce38cd484a293335490df0bf44d50f14e1fa9228efb7cab8fd04b12c4b12c4b188a16ac7447848b5f8049bf4e3215b25adf1368cb294d969f6f7ddea91657f0810f007))),
BL 3 (P 0 0x8237138ce384f254c18f 0x42ac9ce3953256418f) 0x60c70689422d986f4539d2c9b086c2ee635665867820b34493ed417c8a2d6de2d7f0edc8a13abc2634bfb24f0920a4fa0eb6d8febf749429f5fb8cb81db916d16860e90b5f9633b2a5bc431fe2e0551a5213e620aa1bc4b82176ff2bcf67572a44c40ae6f2107007,
B 0 (LB 3 0x104d2b9f1c613c055 (BL 1 (P 3 0x8268e25ce3843254408f 0x46f08e4583b252408f) 0x104d2bd29c611c06d)) (B 0 (LB 3 0x104d2bd19c615406d (P 1 0x82695e90e3843253408f 0x104d2bd29c613406d)) (LB 3 0x104d2bd19c655c115 (P 1 0x8268e190e3847254408f 0x104d2bd29c654413d))),
L 0x104d0c501c655c3f5,
L 0x105c4ea99c655c33d,
L 0xf682aa99d65b40dd,
BL 0 (BL 3 (P 3 0x7d3c9c9619c0a5 0x8dd69c8a5940b5) 0x8dd69c8a58c0dd) 0x8dd69c8a5b40dd,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q9:Row 9:=⟨B 0 (B 2 (LB 3 0x24bc534085daa6b1bef9d35675bd93efab083815 (BL 1 (P 0 0x485b0209522dd2b3cbaa020238a9a7560790ae5fc0072e129729d0d78acbd94990ac65e260391d9953e14c0e64a778c3faa89af7708482d 0x4860147d123890cc467545b01eeeb7d3b7bfc0c6da4364b3041526eb0e80e91b990772922dc84bc0f6120f81dd124cd2afac52c78fa54fa63d14beba5947357bff860977edf0607d845) 0x90ba977aa48ed820e07d)) (B 1 (B 0 (P 2 0x90b73e75248ee01fe07d 0x90b8c65ca48ee03c84083e84283d8410002195) (BL 2 (P 3 0x485adf955231ed4edb0290ef3008076f54b461f68808381d 0x24a299755b12efae3659aa07480d) 0x24a29990b5d392658ae41c076815)) (B 3 (B 0 (P 3 0x485aea59922dc51b6d7715b2a092c8c1b906e772015e765335b5ded07b151b06fa813d8ec53685394260dc7e4f51341bc26341b90b7999596151e86b541b90749a304bcc2f584081845 0x90b8c65ca48ee03e84283e84283d8410002195) (P 3 0x90b9547b248ed820e0bd 0x24a29957f9f54b3271ea9f07880d)) (P 0 0x4945358003e84284084503e84200020cd 0x24a299ac491f3966bf319f078815)))) (LB 1 0x90b5dd50248ea03603f0360400368400002075 (P 3 0x90b89b4ba48ea03604003884183684000020cd 0x4945328403703f0368410380440002075)),
B 3 (BL 0 (BL 3 (P 3 0x6a5350161f863a173e759e9fcf176340cdd942d0da1bd4d340f0e88fb77530f0d4e0bbcce0bb1245b1ac5aaab26d4fd4e3494963396befda34ccce83f27fbdca4f5f8129ded1c89e2b32c2197be6ab8ee1b9aa305ffa107007 0x428e7752234b38a0d3626d420b557433a4eb6bff40371fe470244502702244e08780d) 0x428e5c00274a9c9646465d1aeb110809237dddffc8e0269d31980da2c9b6022b3208580d) 0x214a535cb5a4f0a74d9edd599102eebd5f09807b85d) (B 0 (BL 1 (B 3 (LB 0 0x485fbc33d23072dd619df91c1b906e41bdb60a14c06e92b348a86e4d59e2741b98135f5f8cc2e6625c1074631006e41b906e41b9070415a52b01bc72001b906fd31a06e42f30708582d (BL 3 (P 3 0x214a532749712a5316308c78208781d 0x929b56e7ab84204804284884284800023fd) 0x90ba38bba47ab82260bd)) (P 0 0x485fa484122dd95bfbd0001b91c92b358c87c2e5a5abcc52b1b91b91bc8fa547537c46cca0001bc1f5371e96c7d1c659ffbd1c0a4f1b91cd628dabefc3f08682d 0x4868ff02123572701f931c4ac53c66b9f7ff2d802ad271ede711b63054f108680d)) 0x24bc531eb951660841af65799f66085815) (LB 1 0x90b85663a47ab83704203704183784280020cd (LB 0 0x485c78b6d23147b5e3c2fd6eecfdc7c90fadf23feccffa0976921d7907a3ecc63207b80d (LB 2 0x494dab73b57f64f986604b6706e6156cc42607baad (P 1 0x485be1fb522db14ae0bb82ed3063ecc89ec7981e5677189f0a627cdf400ac997ce7dbd28d9d8284d9d71c7e96d38c8414a8347b81c5a8562b0089cf972904161a2c21a842f2ff073845 0x1614a24e7a5932a0065a6feaef21439ba18ef707181d))))),
B 3 (BL 0 (P 3 0x6ffc4f27e78bbd091f8f2a70c765dabd42096c366bd1e541372ad8f2dc28a2dd87a445dcaba57ea327d538cd68f01e2445f8ab376d36075b0b96fd67978cd8f17cb774eb7d25652a627d1628862140c090bdfe40984577428726d246fc2107007 0x214a533b5fb569843ccba3d25f66089815) 0x24bc533a0d00f0636b18bfbf0bcc6d007f85d) (BL 0 (BL 1 (B 3 (LB 0 0xec9a5f202e713a3203e1332606e4f5b9ff5f8a11d7177ed7a0ff894e4dcb880dd368d6fcdca37aa4ff105a0e372912241b96e39a7892de5b08782d (LB 3 0x90bdf4cea47ab822e0bd (P 0 0x90c6d268247ab82360bd 0x90b91c7ea47ab821e0bd))) (P 0 0x48628942122db228312c00baccf0731f6908e2b8aeace6dc4389f20b347603c77eeaa2285c4a593190e021b31006e434ad114c720dc7eaa222c352854cc0b3a5353531c1edf0708782d 0x24a2994f6223106484a19f07c815)) 0x24bc53224e3628b93fdf0a4bbb4e74a089815) 0x90b82fa1247ab83a0460370420378428002075),
B 0 (P 3 0x68ec01555f69447820dc8be1f1976e6e57fb6df7e479f907818baeb33607cb46a633ddc0574abf3e66a2758276b82084f9864b12c51a346266a9c8428295eba8e05b1e6e6b96bd2ecf6d314db6f4c3d84e7bd49884f8125007 0x22fed9e20aa3665b32f1b46d475da7a6bbb271872d9fbdf1ee396c264d354aab727c33c46e921c8b865b24d9655587c88acce65fc1f60ca5fc7bf4f986ace302bafd326ae6526faa49781cb5d36a9d8cca83dafa3f4d9ea4afc52d507015d3c211b007) (BL 3 (P 2 0x68fa73a2c99c2df35c4bdc49956791e76659edeb3dee60cba94f537fc7e5299637d2f593f7724545483cc2bd961adaec9a6d4e447c4bbed4041bbcaba0dbc839edca5665cd5e38777434e1e44b75f3f87f11fbd135dceac8eb0fd69626e920205532214cf5ba2506b6020365010f007 0x4124a709b186afe041b097f963ca0f04e9bc0759ad) 0x24bc5347b97e65064b6e2c07585d),
B 0 (P 3 0x219ba770d2f060ac1941056352bfc8e2823f0e58a7cc143156d30475572028ecc2583fd50ba3ebead38baebad472a74e46ef6e5b9731856e61679698627f3abf9d58806d27c622974ebb99e7920237b482da22bcdfbba1ffa12b007 0x4124a709d2980ad8b100e92c089a95) (P 0 0x3750f80f48915cc178cf8ae9bfb165ca96320126755d99da0bc105154b3010d13bfcbeb30dc45cb265c25a2fcae0e59d5c5eb4d41da0ace9514d6c8e6ad7c3721b90dc86e437231a6fb68fd83186db294f3009f510500356787d7ce60d305a22d09ba3871092311cbe3b428883498260107007 0x496fc18c4753cb982fe57baf41c18364c2e1eacb7ae91df2d310af8a504b24e079815),
LB 0 0x219ba782efba332d1f470cf93a1474eeaa38269b47593c4b7c95bc7d7398e3774c456ebb0e258c6a1ffa909fa57ca39082a1f772e5e79cd2ba66cbe95e9882dc90e382e215aee0d7fa62e7a007117a0b4c1c08c38766b94128ce0fd5b2ce38de125007 (LB 1 0x1fd6d85e4788c72cf48d9adcda5579b46c4bf9ade5726b63ce3653e719b6c7cbc6bcba822567ecc05bc96ec765726621db7b15cd462438d667752b52b52b5806116e3bb4e265b17bcc3dd9977746dbf54c446e24b64d59a0ce002bce3615cfee09c9580d03036a60ff007 (P 3 0x1fd6d9014aa12dac4501a8185facb5d557d9ea51d3eafca7a58b6b08733f3c8665eef058a3f9d8f082df3230aab2b0b5c356aa720878299b93726e4dca6c66e07dddde79524ca1dbb47ffb89727d48daab690ada32843478f6e7d953d5edcede103007 0x22fed0f6af9820839476900ea7e2a58936b7ebe6c2a672cfc1b0e3231f99442e2ca2e2b5008480268dd3c62a4816637072a4421f33572c214b71b91b91b9213feea17a02c9ac49e87c034dc385a4f63da85daf5c405f4890a9c1aa32b09e4d44cc17e0b109a3f8a103007)),
LB 3 0x6a0db8278b68763f3f4c8565e15a33ae22e5f267926fdc30db77f861191b4f4f7e449e7663764221f88d817fc9d66776e5b96e5b96e678ab03b322639f9d5344fd76646f7b7824f39c01d1bd6079bfa3bd3bf3aa89fa113007 (P 0 0x219baac41c00fdddc88ab8b0020cde5290dc6a016ce8459a6ff16c0cf1885f8d9d54110fc2137722ed05927d55df584e8bd84b22634cdc4b2c12c5ac980ef157bccdc5d339430862491a820d143f4be3e2a9cd5f580afe10812b007 0x22fed8ebac769aa9aff2467e3a3291145d3101dd615f2f1ec6da5a9ef66550d0e7a00a33fa6fbdaf4a661fa4a9df2e2f06284d6cecb7ea5dea7cf53c4be7e4227f06e41d452c426b084a857e107c1e7a0bdefef4b7d5d3fd288b8262a195d70c9d80e81892d43985cfdd4202972362ca91d8cddaef236107007),
BL 3 (B 0 (P 3 0x11df6c89c8a11c0a5 0x8ef3990e4583b252408f) (P 3 0x162011a95d24594d254c407 0x46ebce4584325342bf)) 0x6a0dc2d1af86d0d65d6c8ce25bd3521efbd81885c6bb0d7351333237259335db4ecf651e113bde6c9b7ce8ed598afe7b13a765e95d2ba574ae95e52ab31aaee006aea7060d7c5e084c59dea515d5fbd089136d8fe0327d487a4f94050de117007,
P 3 0x8d6cf44e4594b25441d7 0x68ebf6348780c1716cc0bccd0b362c392cf6693a57f40bb140876b762d54903348ae210f53daed76e0fa52df73b9dcee77494b8e9c0bec3bfa0aa4f88bd65c2f15ed3af62563e5294ad5e7404034e11f007,
P 3 0x11df6c89c8a5540dd 0x8efb75ce4594b25441d7,
L 0x586905b735ba48a52c14d,
L 0x11dd7879c8a59c33d,
L 0x11dd7879c8a5940dd,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q10:Row 10:=⟨BL 0 (B 2 (P 3 0x24bc53407018477ea5aca30cdf6608b815 0x4945344183c84684104c03f84a0002075) (P 1 0x4945344183b04503d84803c8460002075 0x4945344184104c03d84803c8460002075)) 0x90b64d49247ab83b84803704203a0458002125,
LB 3 0x24bc530b8f1f556371a540d3fddd5ff2dceff21f9f1a49cb7cd21b89cf2a7ff8cafb6f4ec7f2d1031cbbd51fb99079955 (BL 0 (BL 1 (LB 3 0x24a299278d9e38b83de7913230623cf087815 (P 0 0x24a2995b762201bc7054cb704fa76057c357c1a5ab50360201c19ebababac8862cc19ebac19ebbc9af09182d 0x24a2998b7d28a02010341c087815)) 0x24bc53201001230acd03a6083815) 0x90b896fd245f203e84803b04784084b8002075),
B 3 (B 0 (LB 3 0x24bc539a581cae692d772c08f815 (P 0 0x1c525aad9c7e89c700dd12caf204af170eae40961b21a23764a270974e95e412ef42c57e94a702be26dc5dfd90be729e5a9be6d562dd366e4c2ef4ee81e4ecd434c91884a63c51788fdc58be9a4751962413d007 0x1c527ca396e939c8836eeae91e33bc3c79368e1a8a8064fc6f8fc69faa45ca68e178a2e0bb6ed897c40386d117a1f73b9dcee7756fd5f781e58bdb26b8755d4ec2aee7e4e43330ceddcdbee68045f37c24137007)) (P 3 0x494dab7364800ed7ebe752e16528ca263c9f09808bb35 0x3e68570aa110411a95d646694b6e4f256c157e11ee69d226a87b68531448fe270608469bb7ac9d3a7902aa72b10bd0c2d61d7612fd389792f680e046915e1274fff958c32e033b1aeec143dde511e9f90465fefa93428369f0f4b98efb6de8608ee0ee0f4c7d341aeb7b1bd54211b007)) (BL 1 (BL 0 (LB 3 0x24a2994a2b0dd66f17bf2308b815 (P 0 0x24a2992deb84b02e838003d6ee9ca2b90dc64773bdb6eae630f2591b9000dc86e5b96e5b96eca59d1bab96e46eae6276d77709282d 0x24a29991e8cc54708c367b511086815)) 0x4945343d83b84883f04c03d8498002075) 0x24a29957be27a3b774868f589081815),
B 3 (B 0 (BL 3 (LB 3 0x113510e9fb791707fed31f005f6186c6cb5c6725a8d32df218abf28317a20de95fde1b1f272848b0d30df2ec11f73b9dcee77536ca1757f723b0072af344aa2a8dbb5452478047d82c0e738a35773940137007 (B 0 (BL 1 (B 3 (LB 0 0x4d48e66782120b4287 (BL 3 (P 3 0x4d18e66782520c42b7 0x10a4529d097dcee7d431ea3183067425d937ce244a613b91bc5ba3fa4951c3385811d566ff8ec1cf03be0bc0e7) 0x10a4529d097dcee773fb784f830b337ac17304253e312676fdbf3e95549c39ff3c82ab826322dde783be0bc1f7)) (LB 0 0x4d48e66781f20ac287 (BL 1 (P 3 0x10a4529d09996cb65b7ce3b9a79ab8cb622fa579358e72ace59aed53f0a5d6ae00e300150af533cf03fe0bc0e7 0x42914a74262eb3d9aeaf088cdfec6932dd225adba1c497681bf6165fdd56f8edb4b36f5d03fe0b40e7) 0x42914a74262ebd6027fc30f15d968bd20e9b8056dc7948e3d45bd11646f70c19920d596283fe0bc1f7))) 0x1731a7ae9266782320b4247) (BL 1 (BL 3 (BL 0 (BL 3 (BL 3 (P 0 0x1731a86a1266782720c440f 0x10a4529cd4f954dc12b0e5950dc87f1d2e753b99a771f2979441201c939cd81d72edb7fbe06814a8b3bb5e3c3958855e314b5e8111601c83fe0cc417) 0x395624a055f87caad66aaf4ae9a19fc756369b2ebc006a304985b86cc55f8fbc745d7690574564d2963b1ef3ccbd84b12c4b12c4b24395cb61003c340f90d2d916243315b1eca960dde1eb86d6e22ed82f30d43508131007) 0x395624a052421593ec3999a94a0494c675b78562dc52d12de240434b97b68ee7d40ba9c342eaf2c11b066ee7ccbd84b12c4b12c4b24a79c66c1a7e1003ecdde7162f7165168a1351885e0dd58e020204484d80ff08131007) 0x395624a05b8aabd45df3fdd01933a9e016119bb6ccec432d5ccc4566b65c8cc1337ffb25bbf48685ad831ed4e999f6e5b96e5b96e6bdce0768e0135a1d969e147938d19c27ef453d2be2d4750367e57317205dc90812b007) 0x395624a053eee4f9adabd2368b50da0c26e8cc988b3dd60c34500e41ac79e8590553a7c42131fdbac7d03e4954bd76e5b96e5b96e6900930ddd19daca802888108fd87e37b00b7fdc7684b5d6476c4c95ac8cc60fa13d007) 0x395624a05569a094238e5f18892de54014fcadd7515c4e6068f3eba450984bc229359d68b3930aea8cab8b44eb52f6e5b96e5b96e6b2844861f701d674a202346d8a10b54bd2e4cd6d2e35dfe6a961d39148c1c108131007))) 0x395624a05211f4fe6c797704d7836719493c153eac3559457b583e4e745f352d7b07b2e2726295cb4cb85678e8bd778435791fd784f2174102891b75618baef659bf2f9dfbab5ae88a96a5ef6c1a3bf6125f692b0812b007) (BL 0 (P 3 0x395624a06f0c387648c3408e23fa534305d0da010138d2c6215a0b5986b01dc952fb90929c094b0b2249c38dcb52f6e5b96e5b96e75d39aed72ac729016c64ef208eb16c8b5d1459ea534beb44acffcb7a3be0010812b007 0x395624a05866ed0eb92755c19fbc560a8c64dfe0c5f1c2ef3930dba9f0330c903878fba470e738711b15098b9129a5587d4538feb63807f1e4d1be8a6442bb401a75baea93c19b646d756a33022b5586037809357c888c57f7340bc87b6089acda37d28812b007) 0x41c6047363f49b29563a8fa3a25f660839ad)) (B 0 (P 1 0x1c5274b6fe9d21c56d82883c2d2b1050c59968593de7f46b0ebbbae160d43fa8fe2faa1d280833af3dbb9cf81180fdf18fa5f860d4bea51c9a574ae95e0a501e60f4a73fa6773a2be3017aadd8797e039d7f2a9c5e521ee5d771c84345bb10d0131007 0x395624a05b44469d3fb711056645645596595b735dbf9d3ad9828c66acc5c0b35678003ceb47edb0d82f5fbf85dcee774a5ef8f7616a0056c6c5bd38d90306d0b7ec076227b7539787085d7483213d007) (BL 0 (P 1 0x1c528b5afae441c69f54217ccd2ee5318e53ff5de702a99742704f25950438189045eef17514654cf328b8becb21886d07cceb98d4bcdc9b9376bccf6bfdbacb0df5ce882ebde52c99dd065f00b7373714d932f67b01ed19d3a46ee9dae229b4125007 0x395624a063e8c6d8a8c2373fc86c73d2a4be88dea40ad8fa91bb9cee45ab05a26fffdf04a9f7f1b92ccc7903535caacb2798f057063d87be4f41e9b539398badfc32a75e110eff22b94e5e00e043e8c38c3dc3bcf812b007) 0x3e63cc228f2fdaa4f3a81c48e5515a39d5f2ce8403fac2fdc4f8c352ed561aec8a51abdc82e304585dc0808bf409c978bab33601e96fe5c3ecb8725c2294f3486b5b8ba9f9c5af6d907ca242a3231edec5a6f1c677a2982b6620845d18be94c78f497dc977c107007)),
B 3 (B 0 (BL 3 (LB 3 0x11351212bc9d16838e336887824328cef7758f30ed8939bca3d2b6530c527a542f262b63d85a4aa6da3c693a58473ccbd84b12c4b12c4b2a9fdcd24aa6d37a5ceeb69b41967e80c35c5a4f93d9a462305ede66497fcf508137007 (B 0 (B 1 (B 3 (LB 0 0x4e10e66782120bc257 (B 3 (P 3 0x1731a5c71266782520c42b7 0x10a4529d097dcee77a9de9550304312c8137ce243f2c94361e93a3d98849d4f858116df6538ec1cf03be0bc0e7) (LB 0 0x4d48e66782320b441f (P 2 0x10a4529d097dcee774170056f66c622f65909af07242f61a4e9489d2b56c1e83b58ae4fb9eb0c94f03be0bc0e7 0x10a4529d09a78f1e96117ffe7b65a38fa9dd0fbfe515120b566b5ee129790286b03de0bc0e7)))) (LB 0 0x4e10e66781f20b4247 (BL 1 (P 3 0x42914a74262eaeaec43e6acedf45f5485d1d63c0c8aa4f87737db3e839d47f1b0202cbdd03fe0bc0e7 0x42914a74262eaeaeaeaf088cdc78b032dd225689afc4976817a500dfdc7a76567bb36f5d03fe0b40e7) 0x10a4529d097dcee773bb9646e1e0f3ae364f4031220f5a809ecaf3fd6b1fdfa5d73ca45b53fd08cf03ee0bc1f7))) (LB 0 0x4e10e66782120bc257 (LB 2 0x1731a5c71266782520c4257 (P 1 0x42914a74262eaeaeb9e3dd3d54916669d72ae4972aee7e6a7c8f46cffad5c7d1cfa56f5d03ee0c41f7 0x4d48e66782720c428f)))) (B 1 (BL 3 (BL 0 (P 3 0x395624a054db46e63ab05e9231c23512315656da704d751665f08b40526367e171222feef4ccf9dd379943080199f6e5cfd35b96e6be9f532119057a82339fc93996316f5545c5c7139331fa2cf9d8cf32db4fe4f2131007 0x395624a05a6c94aadfdae74e2e59e60cb7eaea7fd37977b825b91c12b9a5d51e28accb8dd645a3db5b76993400bd84b147db12c4b2248ce5fa5a3410011fb0ea0c9cd164ec4e43dea7cf6f1b276d3676615656aaf2137007) 0x395624a0631045d45005d450060a0fddf0a6ddf0a6ddf64fb37c69b37c69b3747b1b419e9b419e9b2280587cfe187cfe181412b0999f52b52b52b52b52b6b4d07dccd07dccd07dfbc5b2e7c5b2e7c5b2866a252e6a252e6a249de6e6fbe6e6fbe6e51498131007) 0x395624a05d7335154c35154c354e0fa3a5f4e3a5f4e3a85ee811ed2811ed280d01e20a8ca20a8ca1ed55b21c9f321c9f31b50b61f0471b91b91b91b91b934b6ab1356ab1356ab15bc3bf55c3bf55c3bee7435ff9435ff9435f7197421d97421d97403a98137007) (B 0 (P 2 0x395624a050f54d729c56e1542f20586c5e9b2667cd81016a132b3843441834c4d8e96f98d9bc72ecb0769934027676e5b96e5b96e6ae3dea951dcbc0dba42363c6feb16bd57a8340a89731c259a4c8fb9fd656aaf2137007 0x395624a0532fa0a0e14589bc0f614652b02bc6aa6fbf789a2dd065a54b3ab42536914201bc72650a10f69934027684b12c4b12c4b230a289513da41001fcba079c135164ff4856b2d5f9c779e81f7a04f21656aaf2137007) (P 2 0x395624a058e5f62dc99f62dc99f6318bb414a03e414a03e414a6bf3af46e77af46e77af3ee4b43676074367607434a7125089ea25089ea25027c480cbd706e41b906e41b906e433c525324c525324c5253281f18a3a1f18a3a1f18a33264cb00664cb00664caf800550d880550d880550bc028137007 0x395624a0513f62104455c695e5604b4feccab27bfcdfbdf5fb3d832b4848722412301f14173bec213c667f73b9dcee774b795e71efca1fe3bd8c194640dd20c7ebebb3fcac1f8175c63f380332a137007))))) 0x395624a05d7cbd69a094fc3dcf3c40898c1fe4745e472d9ba4bb5906f0eab50a3a6a377f0dfc83712ef83fcd4dfa3780f3ff23bc9cb71faeedd513f317a9fb6f87c2889d19b4213fd17dd277d4013d007) (B 3 (LB 3 0x1135142c9aae5665ac97aedc568dee541d1c06bf147c0f31ab4da755c22ed6cae54a33ee47a7c3582a04f1bf738466f0484b14b4d131762e2fd927333cca0b0fca3e84ce7bc81051483de8422822bada13c8dbb3e1a79fa11f007 (P 0 0x395624a05747a292340227a67be4aaeb8b63aef2f0551de6505ad0019afce5eb905f67a98a21276f0766890a70bd84b12c4b12c4b24d1d0a018b4220eb9a8ec74a61d18796a9363f404f0e56fa0fb607f66e1ee50812b007 0x214a5323fe2e8540f6312c089815)) (P 0 0xa1a6b67be8555ad4169df01981604c0e96d2e0c680e4d4b4a932b8a620602e3a031cf94f909f2f832cd82f665b2d96cb65bb7b59a0b7e3e15ba3141e77bb75d6fa0f1ec7901c1700185971235f94012b007 0x60849e537d1994eaedff7c9e08d8d5))) (LB 0 0x1c52715198c5a9c598e722de4eab4691a8bf02a253e887b90087b563d1c659a26c530ba6ee3b5913708a8191722126ddb4339dc451e908942f71b91b91b91b91b931397c3c797f03b0493f6123301baa99e5af21eb371020dc4f23705a4e6363cddcf2070b5a498137007 (BL 2 (P 0 0x1c522a003e18d1c61a971418b1acdb25eff52c5471d0cb5ec3909ecee71320003c3e88aba67bc14a4ab5358774c220e70bd76e5b96e5b96e770f7848964380f2b719e0e02b36a0d2e5df901e616c1cf42f1ae88cecaf8770812b007 0x24bc530532f034ed21e79e08b815) 0x1694acf900d92df808ec53cc0c6181319a34a15fe11908980d)),
LB 3 0x6e950096a2594578fdba795857cd43b38c0ced8b430704cddd286815042c8f3709a9f5c0a9d48e7d9efa52df73b9dcee77550a83814840142da38086958732777066787e7de5ff8fccf6d846b5f4e11f007 (BL 0 (P 1 0x395624a053985453ad0d45e8941f08cda96a36b362e05006587d32edf2acad0bd66b076b5ee9122e0c82cc8b8639688c4d4beac37ba6bf6e983baeaef3baa14b84c50cbb7fee47a6602059a7d15f1b512d20fc04da530626f218a40de137007 0x395624a0556d5b44833216115ac1a839210fd3269a1b5af93e390c94145c7a930f56378b653efeb37c0fedfa0f43c9416d89d633f52f1d47471c89c91b923dc1fcec71bd7c78f85f3d4089c04577103b7a6fdbdb0e06f29ffd9b483c439d6245af8e64a6131007) 0xa1a6b67be851a74ff5e9873f400557ffef21aac7c6efde5b01936d6c0539a1b7f95d0b0ab230c4ce7eb0e2c4efe9bf870602f5cdc9b93727d7c1a848abe982c0aae782f0770a783415602b08699ee5ed78f8acb85fc6c097d2a5ebf80de125007),
P 3 0x219ba6a9f3b5b598e8f5dce72d78460f27db11a6d7ae684cabfdfa86ca14e06ab440dbcffe63dde7da831e3906b10c54bc5173d2c11cdc9b93726e4dca521e209d92e13296284755ab78c3b54300b6e924906aa83c33adb4cb3477a38124eede12b007 0xa1a6b67be8530a7aab0a119f2f962d4d008b08e8f9e2fff54462fd34b9355575a8c3a29d6ee8f1e24891f48f7d8afe06d0b9d9cdc9c2b0a6e4dca9020edf489e00af31a4a25502c31cde1bbe4d64270ce78aa279c51e44726db40126cde12b007,
P 3 0x11df6c89c8a5240dd 0x219ba1fe87ad7099743fcba3ad1d68eb476e3112b645041630560e4cac8436e6adf5b22e49ff840eb98e104a024ed3a7e36970dffa65820f341715ac11ca5652b29596c844a6d9f2db08dd37b517d3f11f75d5dc70c89e20017df89a51f6924e835c36d508f47e9cbbaccece998a6e137007,
LB 3 0xb7045988a53c0dd (B 0 (P 1 0x1731a844d266783724fc2bf 0x9a39ccce10c0a5) (P 1 0x219ba4c08db026d98239d3ea11e4ad615a4f78ff218581269afcbe4d4ccefcdfb0c1a85f1bd0d095cba669e8ebe3a4685b85a8f36bd41e2357cdb19ac52153236b5f0971125df95054cc97bf2ba6fe12157bb8c16f4eac20e73ff8a21efb6c0d80ca1dc48f98ea6149007 0x9269d48a52c0b5)),
L 0x11aca479c8a57414d,
BL 3 (P 0 0x7e369c1656c0dd 0x8dd69c8a58c0dd) 0x11aca479c9656c14d,trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q11:Row 11:=⟨BL 0 (LB 2 0x4945344184a05604384f0468528002125 (P 1 0x4945344184104c04585084384e8002075 0x4945344184a05604585084384e8002075)) 0x4945328404385103b84784304f0002125,
B 3 (BL 0 (P 3 0x1374debccd8d55ca38063a768ff8e5d54d1839105b24b27b0b48a72da2586720b8f80afca0a5be2c2ffb042d774236fca329aa18bc1b42e71d30cdcb6cb166db1875c95e485e6ae9cd7274384a3fac753ed789479a0cbf9564f797c273adc214324f 0x1374debccd8d5625d6181f0d7c7d8065aa06ecf7cefdb9dd0ef268c49734f8eefdbccaa93a837e03716bf2217dba74d1cea479c30df7b15c9c06889f79e116208662311f6a287882ce2a8f0e5e4a683214324f) 0x91dfbab1247b282262e5) (P 0 0x4945344184685304a85604b8588002125 0x4945343d84184f0438518468548002125),
LB 1 0x24bc52ecd2307ba87a9e3cb16c0b725046030eb0ab917efe7586bf2e023d5fefdf88f98d1095955 (LB 3 0x90e47f52247b2824a0c5 (BL 0 (LB 2 0x24a2994a2b0f8db80995a609e815 (P 0 0x24a29959c09443a5db4c57c6ab522f6eca3bd128664e362001bababababacbf4bac510bad2d8bbcc8e0a782d 0x24a299ad780b5e33a53a08e11099815)) 0x4945343d8490578438518468548002075)),
P 3 0xa1a6b67be86806a17d2a9012b0f1b4fa69e13d840356bc02b17072b79a4fbe4b5a18a24d656c10cbd003baa349d4f3b98b8f368d029e871b91b91b91b91b9371b3832e4e091b1d688d92778383259fa80359b9cd28bbb852a526f608c463109c9e1afa9aa6131007 0x60bbbe5309157524e78f0cf6aa11fb098a95,
P 3 0x7149bc4f2d443718bfb67ec6d564af4fe41f4515a82038085a9a289c9664b63d9d369749dc0614aa43e30d578f030518d8fb0f25bf594e1632d5aed300ed3a03ef2d9e1a1f8881d199a383bb0ff931c2e7f4c9eb7175bd2713f0221e1800147d0095a7fc7c6a3097757f81be20542a9d8007df5013f20b5df8adac08aa31f4deb1c680342d10d147de13702f 0x60bba4993f319c4b752071ad5f2ed59053c309b9ad,
BL 3 (B 0 (BL 3 (P 3 0x9a39ccce10c0a5 0x2e63548aa4cce0f40a5) 0x1731ac909266783724fc2bf) (BL 3 (P 3 0x9269d48a52c0b5 0x629948a50c0b5) 0x113512fa93813764e693368d1b49cb01cff062bf213925f8e17d98e0a7d5ae67b106c97dee15ffebdace635117424ed0fe4ee44f7620ca762552fb932d41fbd507afa89e0ff9592b131121e5bae67ba56b59a17dc51b116143007)) 0x1c5252c6cff825c62b19d8b4722e4ba471aac54839d274aeab18a3f33cb8bf97ae49d91d7ee0d9a7bd4c3ce4b698833cabd4e451766175d45089a34242ca91f82eb7d8c3ec37edd624fcb1d2cad447df52b54f11752b53765846da2c998443e3a5c0a6c69579a70f1aafeda9aa868a5c3eb8d30fbebc91502b24a9ee1d72e3a59925846df1a72cc05a836a35782486231dce9b1a614302f,
B 3 (B 0 (B 3 (LB 3 0x98a1ccce10c06d (LB 0 0x2fbfe1efa4cce0ec035 (P 1 0x6298cce0fc035 0x98a1ccce0fc065))) (LB 0 0x2fbfe1efa4cce0ec035 (BL 2 (P 3 0x98a1ccce0fc065 0x9c29ccce0fc035) 0x9c29ccce0fc035))) (B 3 (LB 3 0x9269d48a534055 (P 0 0x2e634c56a4cce104035 0x9a39d48a50c0b5)) (B 0 (BL 2 (P 3 0x98a1ccce10c065 0x2f4007dba4cce104135) 0x1e921a0cce10c035) (LB 2 0x9a39d48a50c0b5 (P 1 0x98a9ccce514185 0x9a39ccce50c055))))) (B 0 (P 1 0x1c5252c6cff825c643389357205ed7b2058808195d39af38c1002a912177ba3a1d130f37504c3a443ba7a026a0a24c3f9640c3c6722cdc9b93726e4dca9394b5e6833a8dfa4f9d2850e82045dd35c1f4a4109984152b22f9ca295ef794b568cc149007 0x1e59541ccce0e406d) (LB 1 0x1c5251a5035afdc5e0e306eb8422c7c4add03750a51eb53059c465bae4e2f0737f69ffdbb87dafa2d001713e59195bfcce104deedd3f1311cadc6b52b530b72ca7643b9317dc54cd32b4c37b2f1d1cf2ed1c3dda5693679cc92498fbe813093716e50327be5a8a6149007 (B 0 (LB 2 0x2f828003a4cce104035 (P 1 0x4d4cce0f4035 0x2f828003a4cce104135)) (B 2 (LB 3 0x4d4cce504055 (P 1 0x2fb7ada424cce514065 0x4d4cce50406d)) (LB 1 0x4d4cce0fc035 (LB 3 0x4d4cce50406d (P 0 0x9901ccce5141c5 0x2fb05a59a4cce514065))))))),
P 3 0x12181079c9656c0dd 0x5a99c8163541c8a51c14d,
B 3 (P 0 0x12181089c1654c0dd 0x99f99aefb537e511e56c115) (B 0 (P 1 0x9c19d48a1040a5 0xc3205981654c0b5) (P 1 0x98a9d48a51c115 0xb95c5988a55c0dd)),trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q12:Row 12:=⟨B 0 (B 2 (LB 3 0x24a29982e3731fb9fa28850a4815 (P 1 0x24a2992794ab3bcf4fa37c794d0037aab006d6e946f26b9a604754707f01044fd475bfc700b282d 0x24a299849c8d52068be8850a4815)) (B 1 (BL 0 (LB 2 0x24a299338ecba7a55da1d257eb314b1d93ba251e84a5c4672cd0d36e02cb7113ff100b249955d9cc950a482d (P 1 0x24a299265e8fcdc04593168900201611c19149cda68c0246420dc7c95f7fde29bd0d13b0a06e09fc05e0000dc86e44a002ba18800038b68c0e14a8eace2ef020ae845 0x24a29987559bfc0911029815f89801c924fcac0071bfcb3b23380bbf48214971c6dc9070003726e4e3ee14e8003721b9381ef4dcae13a0a982d)) 0x4945328884a05005085604c04f80020cd) (B 3 (P 0 0x24a29928f48c52b265bfdddc8dd5c83e8ef168000372dc7251db4eb04ef31b93726e4dc9bc7206e5193b111e000ed9e738113579ae13a0b082d 0x24a29972611957292284103816f0cd820daf20a480d) (P 0 0x24a29926351332807d57794e0011a89d072fed1a9c5e00ca77496f24ad495241bafded7db0704de7d4a012d7706e4dc7f18f2e000040ab1a41ef578e64d45090b482d 0x24a29980cf69e6791992dd05c7db0a780d)))) (LB 2 0x4945328485306084905484c8568002075 (P 1 0x494532848430508498568490540002075 0x494532848530608498568490540002075)),
LB 3 0x24a299292c74217d45df64ffde4da655f2db14050ca8f4e7572179475eb242d3a5454ba50daafa38ec6ffa0fe03d3a58da93965cbb76109e8ad (BL 0 (P 1 0x24a29925be31e5bb205f7c6ac629b014ae80daf1d5e716bd3c370469c420101771020dd5b3e75b4a540b88ad 0x24a2998302aaa24cc19d850a7815) 0x4945328804a05284f85804e8588002075),
LB 3 0x24a2992e9480e829fd5e3c9bc69554266bce98bb260ed0acbc8d9ef7679975f8dfc16415f0a4955 (BL 0 (BL 1 (LB 3 0x24a29967a63f06ec29e1850b3815 (P 0 0x24a2994f37c288b9a3991f75651715bd431dcee786af74b90ed6b006e773b9dcee773b9dcee773b9dff2374d3720c182d 0x24a2994dc4af85f3d4a47e0b8815)) 0x24a2997ffd17589ac29a850b3815) 0x24a2995eb10055ea526a960cc6f40af85d),
BL 3 (B 0 (BL 3 (P 3 0x1e59869ccce0e40a5 0xe01d4cce0cc06d) 0xc1087b4a1d122edd8e2eefddbcd45d841fe7768ecee85568b1ff1e1d692304903998242f2502244c25bac7e4eb433ae7ed344a55d4e8f91bf284caabe874040e9dc9ad0a79a5) (BL 3 (BL 3 (B 0 (P 3 0x1e59869ccce504055 0xdf1d4cce0f4065) (BL 3 (BL 3 (P 0 0x9901ccce50c185 0x1e665a0cce50c06d) 0x6298cce50c06d) 0x4d4cce0fc035)) 0x60849e5307077da199c2a3d38170b08d5) 0x1087662ab2245f9829e0c5)) 0x24a29946c6da1f669d5ff644030f5f3b755f6e61f3c78f1e3c78ff7ecf55a245ba0b1155f0a4955,
BL 3 (BL 3 (B 0 (LB 3 0x1e59869ccce0ec0a5 (LB 0 0x27178b2a511120cc035 (P 1 0x99911120d4035 0x99911120dc035))) (BL 3 (LB 0 0x1e59869ccce504055 (B 3 (LB 3 0x9901ccce50c185 (LB 0 0x9901ccce50c185 (P 1 0x6298cce50c065 0x9901ccce50c1c5))) (LB 0 0x1e59541ccce50c20d (BL 2 (P 3 0x9901ccce5141c5 0x2f828003a4cce50c065) 0x2f828003a4cce50c06d)))) 0xa468749d7c082911b9309885d13ecc8ed55ebae2980f46c5a195a8eeda1e67dae543b6c1f6c2a8786dc3453e577e5f239fbc1ac0b7207750addd187629c66248fb20bc845)) 0xa468749d78e0aa51b92e1766567e33d185dcf8d2f6e0584e0e183f1ad28489d04afc41b6d961ee89ca0eb6e2c2545f06176371f0a6f5f749e557ddaab4c07c45ab20bc82d) 0x4222b99340ab676c5db3215cf60bf85d,
B 0 (B 3 (P 3 0x1e3a459ccd654c0b5 0x1e59869ccce1040a5) (BL 1 (LB 3 0xf89d11120e40a5 (P 0 0x27171dca511120cc035 0x2716f20a511120d4035)) 0x1e59869ccce0f40a5)) (B 3 (P 3 0x1e3a459ccce55c0dd 0x1e594e9ccce51c115) (BL 1 (P 3 0x1e593b1ccce50413d 0x20e16c94b20387339d12104016b2a9151d54f8f1eb5bf9cabba80320c381d) 0x97be0d9590a4cce50c0b5)),
LB 3 0x734f2a2d02e2d1e54c0dd (BL 1 (B 0 (P 3 0xf89d11120ec0a5 0x21ab8d7f1ad33fb832e07d) (LB 3 0x1e59869ccce50c0b5 (BL 0 (P 1 0x2716f6ba511120e4035 0xf89d11120f4035) 0x20e114861f93873253eed18ab84cb12113cc39064bf25efcf1d9ce35b10fa0c781d))) 0x72693dfa7f9ccce52c0b5),trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q13:Row 13:=⟨BL 0 (LB 2 0x24a2996608e585529e71440c585d (BL 1 (P 0 0x24a2992aec9d35a5040373bacddfae2968532f339ed2e4c801bab90f82bc715fcb01bb3a4b32aecc950c38ad 0x24a2998128952feb9df5130b5815) 0x24a2996608afb0132f25440c5815)) 0x24a29937993c7e8e5ade45be4a6e0716c409a85d,
P 3 0x4222b9940888fe143ee8c2d9e87da0bf85d 0x24a299c7e8d7abbb5d85120bb85d,
P 3 0x4222b9925c1ba4ad87a97babae2f218d63f57213fce7afa6f587f80a4babebac8475d70f1af513a22940cf955 0x24a299337f6331f5509157cbfd65d3e3930ef85d,
B 3 (B 0 (B 3 (P 3 0x72693dfa7f9ccce52c055 0x1e59869ccce0ec0a5) (P 0 0x10d5c76bd1699358e63db637b26586e5d66be2ad45e451bd1ffeb91b91c0a5203d6a11917220e8e471c0c27e02cf55a75291be18fc731b91c3a8e568b02b30cb82d 0x27171c3a511120dc035)) (B 3 (P 3 0x1e3a459ccce54c0b5 0x1e59859ccce50c0b5) (B 0 (P 2 0xf89d11120f4035 0x99911120e4035) (P 2 0x1e59869ccce50c0b5 0x4c5919fa809ccce4ec055)))) (LB 0 0x4222b99488f4b3639e722d8cfb07f6bafa30d385d (B 1 (BL 3 (B 0 (P 3 0x27177d1a511120dc035 0x99911120cc035) (BL 3 (P 3 0x4c59293cc09ccce4ec06d 0x99911120e4035) 0x4222b99470c33bcabef7b0b0df80d)) 0x24a29952fa8bd427c74cb27ef0e080d) (B 0 (P 2 0x99911120e4035 0x99911120cc035) (P 2 0x4c592c4a009ccce4ec055 0x4222b9981678a5d483f0e0b0d380d)))),
B 3 (B 0 (BL 3 (P 3 0x25c8d705988a534055 0xba3fb7ca5f85988a50c055) 0xae4fab285f85989610c035) (BL 3 (P 3 0xc320598ce54c0b5 0x25efa88598ce52413d) 0x25efa885989652413d)) (B 1 (B 1 (B 1 (LB 0 0x99911120d4035 (BL 3 (LB 0 0x99911120e4035 (P 3 0x4c597588009ccce4ec065 0x99911124e4065)) 0x4222b9934db7b5cd4c20999f610f081d)) (LB 0 0x99911120ec035 (LB 0 0x99911124e4055 (P 2 0x4c59c7edc09ccce4f4065 0x99911124e406d)))) (LB 0 0x4222b9996106ad050f2710b0eb815 (BL 3 (BL 3 (LB 0 0x27177d1a511120dc035 (P 3 0x4c597588009ccce4ec065 0x99911124e4065)) 0x4222b99353e52a03664f459f610ef81d) 0x24a2992b7024314eeb518eecfa450ec80d))) (BL 1 (LB 0 0x99911120ec0a5 (LB 0 0x99911124f4055 (LB 3 0x1e59869ccce4f4055 (LB 0 0x42f8ddd2511124f406d (LB 2 0x1522269ccce4fc20d (P 1 0x99911124f4065 0xad1d11124fc185)))))) 0x3b46daeca1c965140b5)),trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q14:Row 14:=⟨B 0 (LB 2 0x24a29942446befa56727d12d90ff85d (BL 1 (BL 0 (B 2 (LB 3 0x24a29960d377956666613510880d (BL 1 (BL 0 (LB 3 0x24a29a130413d966666135107825 (BL 1 (P 0 0x24a29955e7b40c8544b63ae14ade7a20f1825 0x24a29977791d22e3200000001d440ed825) 0x24a299d9f39a4566666135103825)) 0x24a299355ff3c64c302cbababababaeb0c0ea81d) 0x24a29960b7a61f6666613510781d)) (LB 1 0x24a29957ff1506b6f662f60f280d (LB 3 0x24a29932aebd13efbcae019da0f181d (BL 0 (BL 1 (LB 3 0x24a2994a548adab8fba2f60f3825 (P 0 0x24a2994678bcfaffd2732d9b20be0f1825 0x24a2994323043541c968f60ee825)) 0x24a29992ca1bb14cf012f60f381d) 0x24a299488fb9d6b00b3df60e881d)))) 0x24a29a18e1b787ae19f13d0df815) 0x24a29965f06f9ed45b0e440ef815)) (P 1 0x24a2994d513800a38d973c7944965af0ef85d 0x4945340808c0d208589908c8978002075),
B 3 (B 0 (BL 3 (BL 3 (B 0 (P 3 0xf89d111610c035 0x99911120f4035) (P 3 0x136c3c9896114035 0x99911120fc035)) 0x5511120dc0a5) 0x999111209c0a5) (BL 3 (B 3 (LB 3 0x136c46989652c055 (LB 0 0x99911124f4055 (LB 0 0x27170c9a511124ec06d (P 2 0xf89d11124fc055 0x99911124f406d)))) (LB 0 0x5511120e4035 (BL 1 (P 3 0x99911124ec06d 0x99911124dc055) 0x99911124ec055))) 0xab808933ef89a8c108608f88009f8002425)) (LB 0 0x24a2995b05554de1d04da0901d4b0fd85d (P 1 0x24a29955f0b0001b555a8ae420b511c815 0x24a29933854096a27e44eb820103815)),
B 3 (B 0 (BL 3 (P 3 0x4a176dc4002e1e50c0b5 0x12bef551c60fc0a5) 0x12bef551d20ec0a5) (B 2 (P 3 0x25ef665af1d652c0b5 0x5db605523c5252514055) (BL 1 (LB 0 0x5511124ec0b5 (BL 2 (P 3 0x99911124ec06d 0x99911124dc055) 0x99911120d4035)) 0x12be0311d2514055))) (B 0 (P 1 0x24a2992bddd36e24e248bababababaee7614e815 0x4222b992ca70da49bafa2bb3510d5daee6e1d6815) (LB 1 0x24a2992777ec2e024a06df5dc9b96e5c659dfc3e133815 (LB 0 0x84456f00884a84dcee773b9dcee773b9e6694272cde6437c5f79ee773b9dcee773b9dcee7c146a0c9a3fc19c91f7689211a282d (LB 1 0x4222b9992263554c55e40014adef514680d (P 3 0x5511120cc035 0x12bd8611c650c055))))),trivial⟩
set_option maxHeartbeats 90000000 in
set_option maxRecDepth 8000 in
abbrev q15:Row 15:=⟨B 0 (B 1 (BL 3 (P 3 0x4222b993a72d5d3cbcf48babababad67cb51e080d 0x24a29ad2e364fe7970a70a21c80d) 0x24a299423c0266ecc4627c25a815) (B 1 (B 2 (P 3 0x4222b993a73048c32cf48bababfe5d67cb51e080d 0x24a29ad38a7dffa52ea70a21f80d) (BL 0 (LB 2 0x24a29941a7f9afed36147c29480d (BL 0 (LB 3 0x24a29925bababaf47a90babaf0252b0266fb48bc75757abdbcbafa79a94a784bc301bb9583a96cdd8c3018fd (P 1 0x24a299700321bfe4a886be3e472274001af861562207055845ec700e01c28bc42f18fd 0x24a2993c24e452e720ec6216a558515aebbc7b60858c2fbb037952372be0dea7476f99aa82ff8fd)) 0x24a299947c400697a81051f602fb81d)) 0x24a29a14f5f646f0d9f73f6602c680d)) (B 2 (BL 3 (BL 0 (BL 2 (BL 3 (BL 0 (BL 3 (P 3 0x2c1fa111120ec325 0x99911120e4135) 0x99911120ec135) 0x99911120f4135) 0x99911120e4035) 0x99911120e4035) 0x99915120f4035) 0x54948a0ac035) (LB 1 0x24a299e504b5ccd56451408345c837d6a7cb9de5db32cafe8379d6327d60de8ba933c070a30d845 (B 1 (P 0 0x24a2996fd9c8dcee41bbe1ff35c837e8bc928ff1d205bc908379c6901d00de9ce334b87a8317845 0x24a29944c0484e3df4d12d9ca13866376e31781d) (B 1 (P 0 0x24a29976cba300c8717c46be471ab6f23fddb61597c7039a367c705ec11c2e263138fd 0x24a29949fb43ec6a51b1e3d4dea4f8a30f825) (B 1 (P 0 0x24a2997dcb34b9c8718a2abc871ab6f25b012f1529870396bd98704f7581752630b95d 0x24a2994dad4acdc8737250b3dca6307825) (B 1 (P 0 0x24a2997dcb3672c87197f2bc871ab5395b012f30b987039504987047d08fbc2630795d 0x24a2995491b90dc8737250b74ea630584d) (B 1 (P 0 0x24a2997dcb3672c871a5babc871ab5395b012f30b9870395049870407e4fbc26305b45 0x24a29954ad4ac6c8752b6c4ac0a630391d) (B 1 (P 0 0x24a29984af3672c871a5babc871ab5395b02e830b98703950498704099e17526305b45 0x24a2994e3f0fc3bd41b5a49c230191d) (B 1 (P 0 0x24a29984af3672c871ac9ebc871ab5397692e830b98703934b987040b5717526305c2d 0x24a2994e3f0fc3bd41b5a49c2301945) (B 3 (P 0 0x24a2992b00000356700166bc871ab539378e695814ac08bffdb470a0dbf78926305b4d 0x24a2994008cfc3b9cfb5a49c230189d) (P 0 0x24a299e6ac8daef29aaee847a6bb2eddb18b4da10394fc323b4d 0x24a299d0f0d3f24e44d22538989d))))))))))))) (B 1 (B 0 (BL 3 (P 3 0x108761f7d566ec487820bd 0x24a29ad31aa3ff4bd8ec0a21e80d) 0x24a299caa9451314f7635e0ee21e815) (B 0 (BL 3 (BL 3 (P 3 0x99855464e406d 0x55111209c135) 0x24a29ad9d39b6e74104ec36ee20680d) 0x24a29aa6853fddb589c598374fd21f8815) (B 3 (BL 3 (BL 3 (P 3 0x12bd8611c650c06d 0x5511124d406d) 0x24a299418405db6fcd972d19a81d) 0x24a29a844fd2097b25c0a6d12df6579431c7e1d480d) (LB 1 0x24a29acf9016705761e04e15680d (P 1 0x24a29a3ef236d36a4de15a82b1c95d9e1ec750621a781d 0x24a29adcdf73b6eebe25bef05151ba81e835a9d4c461b581d))))) (B 1 (BL 2 (BL 3 (P 2 0x12befd11d250c055 0x5511120cc035) 0x24a29adb1188051d327c176ee1ee80d) 0x494532fa90892313f16d0e88f00002195) (LB 2 0x752427c6245b25650c055 (B 0 (P 3 0x494534b394315f1041088ef0f7800222d 0x246cf7d03e9412d5f8e718a7bbed3cf81d) (LB 3 0x1c805b3cc6e095714f17d15915494c8002435 (LB 0 0x4732b859ca0a67eeb267db15c09409c3d (LB 2 0x48c8422173492dc81b98a7dfd1b9dc96651b91c89c989f99dc481bdc041811b93751f552cf3f7a31bfc871b91b9de27c72f7ca18071d5bf2e471bb3a17e3a38fd (P 1 0x24bfa7adad4ad4c6c70b27de82ed4bb825 0x12168de7de8108069d30fce445)))))))),trivial⟩
end Packed.Four.Fr
end HalfOrder
namespace HalfOrder
def hc8 (s k t:ℝ):=t-t^2+s*k*(t^2-t^8)
def test8 (p s k l u A B C y t w:ℝ):=
 let Z:=p*(1-p)
 (A-1)*y*(1-t*y)+(B-1)*(1-t)+s*C*t*(1-y^2)+
   s*((A*l-k)*(y^2*t-y^8*w)+(B*u-k)*(t-w)-
   4*k*Z*(1-y^2)^2*(1+y^2+y^4-Z/2*(1-y^2)^2)*w)
abbrev mix8 {p y:ℝ} (hp:0≤ p) (hp':p≤1):
   let a:=mix p y 1
   let b:=mix p 1 y
   let z:=p*(1-p)
   a^8+b^8=y^8+1-4*z*(1-y^2)^2*(1+y^2+y^4-z/2*(1-y^2)^2):=by
 intro a b z
 have h:0≤1-p:=sub_nonneg.mpr hp'
 have h₁:a^2=(1-p)*y^2+p*1^2:=Real.sq_sqrt (by positivity)
 have h₂:b^2=p*y^2+(1-p)*1^2:=by rw [add_comm];exact Real.sq_sqrt (by positivity)
 unfold z
 rw [show a^8=(a^2)^4 by (clear * -;grobner -abstractProof),show b^8=(b^2)^4 by (clear * -;grobner -abstractProof),h₁,h₂]
 grobner -abstractProof
abbrev lo_angle {p y β:ℝ} (hp:0 < p) (hp':p≤1/100)
   (hy:0≤ y) (hy':y < 1) (hb:0 < β):
   let D:=mix p y 1+mix p 1 y - y - 1
   ∃ v q:ℝ,0≤ v∧v < 1/10∧0 < q∧0 < 2*y+v*(1-y^2)∧
     q*(1-y^2)=β*(2*y+v*(1-y^2))∧q*v=β*(p*(1-p))∧
     2*v*(1-y^2)≤ D*(2*(1+y)+v*(1-y)):=by
 intro D
 have hd:0≤ D:=by
   unfold D
   have h:p≤1:=by grind_linarith -abstractProof
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mix_lo (r:=y) (t:=1) hp.le h,mix_lo (r:=1) (t:=y) hp.le h]
 have hm (a b:ℝ):mix p a b ^ 2=(1-p)*a^2+p*b^2:=by
   have:0 < 1-p:=by grind_linarith -abstractProof
   exact Real.sq_sqrt (by positivity)
 have hx:=new_prod (A:=y) (B:=1) (d:=Real.sqrt p)
   (a:=mix p y 1) (b:=mix p 1 y) (D:=D)
   (by rw [Real.sq_sqrt hp.le]; exact hm _ _) (by rw [Real.sq_sqrt hp.le];exact hm _ _) rfl
 rw [Real.sq_sqrt hp.le] at hx
 clear_value D
 clear hm
 have h:0 < 1-y^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 obtain ⟨v,hvd⟩:∃ v:ℝ,v=D*(y+1+D/2)/(1-y^2):=⟨_,rfl⟩
 have hv:v*(1-y^2)=D*(y+1+D/2):=by rw [hvd]; exact div_mul_cancel₀ _ h.ne'
 have hv0:0≤ v:=by rw [hvd]; positivity
 clear hvd
 have he:v*(2*y+v*(1-y^2))=p*(1-p)*(1-y^2):=by
   apply mul_right_cancel₀ h.ne'
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (2*y+v*(1-y^2)+D*(y+1+D/2))*hv+hx
 have hn:0 < 2*y+v*(1-y^2):=by
   have:0 < 1-p:=by grind_linarith -abstractProof
   have hvn:0 < v*(2*y+v*(1-y^2)):=he.symm ▸ (show 0 < p*(1-p)*(1-y^2) by positivity)
   exact pos_of_mul_pos_right hvn hv0
 have hv':v < 1/10:=by
   have hh:v^2≤ p*(1-p):=by
     apply le_of_mul_le_mul_right _ h
     nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg hv0 hy, he]
   nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 refine ⟨v,β*(2*y+v*(1-y^2))/(1-y^2),hv0,hv',by positivity,hn,div_mul_cancel₀ _ h.ne',?_,?_⟩
 · rw [div_mul_eq_mul_div,div_eq_iff h.ne']
   linear_combination β*he
 have hD:D≤ v*(1-y):=by
   apply le_of_mul_le_mul_right _ (show 0 < y+1 by positivity)
   nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hv,sq_nonneg D]
 nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hv,mul_le_mul_of_nonneg_left hD hd]
end HalfOrder
namespace HalfOrder
def loV (C δ G E F y q N t w:ℝ):=
 let Y:=1+y
 q*N*(Y*(C*t+G*(t-(1+y^2+y^4+y^6)*w))+δ*(1-Y*t))
   -q^2*y*Y*(C*(1-y*t)-E*y*(t-y^6*w))+F*N^2*Y*(1+y^2+y^4)*w
abbrev loP {p k β F y:ℝ} (hp:0 < p) (hp':p≤1/100) (hy:0≤ y)
   (hy':y≤1) (h1:-4*k*(p*(1-p))*β≤ F) (h2:-(199/50)*k*(p*(1-p))*β≤ F):
   -4*k*(p*(1-p))*β*(1+y^2+y^4-p*(1-p)/2*(1-y^2)^2)≤ F*(1+y^2+y^4):=by
 let Z:=p*(1-p)
 let a:=Z/2*(1-y^2)^2
 let b:=1+y^2+y^4
 have hz:0≤ Z:=mul_nonneg hp.le (by grind_linarith -abstractProof)
 have hz':Z≤1/100:=by unfold Z;nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have ha:0≤ a:=by unfold a;positivity
 have hc:0≤ b-200*a:=by
   have hh:(1-y^2)^2≤1:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) [pow_le_one₀ hy hy' (n:=4)]
   unfold b a
   nlinarith («discharger»:=by clear * -;grobner -abstractProof) [mul_le_of_le_one_right hz hh,sq_nonneg y,sq_nonneg (y^2)]
 unfold b a Z at *
 linear_combination (1+y^2+y^4-200*(p*(1-p)/2*(1-y^2)^2))*h1+200*(p*(1-p)/2*(1-y^2)^2)*h2
set_option maxHeartbeats 2000000 in
abbrev loV_bound {p s k l u A B C δ β G E F y q N t:ℝ}
   (hp:0 < p) (hp':p≤1/100) (hs:0 < s) (hy:0≤ y) (hy':y≤1)
   (hq:0 < q) (hn:0 < N) (ht:0≤ t) (ht':t≤1)
   (hA:A=1-s*(β*C+δ)) (hB:B=1+s*δ) (hg:B*u-k=G)
   (he:A*l+B*u-2*k≤ β*E)
   (h1:-4*k*(p*(1-p))*β≤ F) (h2:-(199/50)*k*(p*(1-p))*β≤ F)
   (hN:q*(1-y^2)=β*N):
   q*N*test8 p s k l u A B C y t (t^7)≤ s*(1-y)*loV C δ G E F y q N t (t^7):=by
 have hw:0≤ y^2*t-y^8*t^7:=by
   have h:=mul_le_of_le_one_left (mul_nonneg (sq_nonneg y) ht)
     (mul_le_one₀ (pow_le_one₀ hy hy' (n:=6)) (by positivity:0≤ t^6) (pow_le_one₀ ht ht'))
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [h]
 have h0:0≤1-y^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hP:=loP hp hp' hy hy' h1 h2
 have e:=mul_le_mul_of_nonneg_left he (show 0≤ s*q*N*(y^2*t-y^8*t^7) by positivity)
 have f:=mul_le_mul_of_nonneg_left hP (show 0≤ s*N^2*(1-y^2)*t^7 by positivity)
 unfold test8 loV
 dsimp only
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) e+f+q*N*y*(1-t*y)*hA+q*N*(1-t)*hB +
   q*N*s*(t-t^7-y^2*t+y^8*t^7)*hg +
   (s*q*y*(C*(1-y*t)-E*y*(t-y^6*t^7))-
    4*k*p*(1-p)*s*N*(1-y^2)*(1+y^2+y^4-p*(1-p)/2*(1-y^2)^2)*t^7)*hN
end HalfOrder
namespace HalfOrder
def Angular (β C δ G E F R:ℝ):Prop:=
 ∀ y v q t:ℝ,0≤ y→ y < 1→ 0≤ v→ v < 1/10→ 0≤ q→ 0≤ t→ t≤1 →
   let N:=2*y+v*(1-y^2)
   q*(1-y^2)=β*N →
   (2*(1+y)+v*(1-y))*loV C δ G E F y q N t (t^7) ≤
     N*(1+y)*(R+q*v*(1+β)*C)
abbrev loD {p s β C R y q v N V D T:ℝ}
   (hs:0 < s) (hy:0≤ y) (hy':y≤1) (hv:0≤ v)
   (hq:0 < q) (hn:0 < N) (he:q*v=β*(p*(1-p)))
   (hd:2*v*(1-y^2)≤ D*(2*(1+y)+v*(1-y)))
   (hR:s*(R+β*(p*(1-p))*(1+β)*C)≤2*β*(p*(1-p)))
   (hT:q*N*T≤ s*(1-y)*V)
   (hV:(2*(1+y)+v*(1-y))*V≤ N*(1+y)*(R+q*v*(1+β)*C)):
   T≤ D:=by
 have hz:=sub_nonneg.mpr hy'
 have hJ:0 < 2*(1+y)+v*(1-y):=by positivity
 rw [mul_assoc 2 β,← he] at hR
 apply le_of_mul_le_mul_left _ (show 0 < q*N*(2*(1+y)+v*(1-y)) by positivity)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (2*(1+y)+v*(1-y))*hT+s*(1-y)*hV +
   N*(1+y)*(1-y)*hR+q*N*hd
abbrev lo_edge {s A B β k l u C E δ:ℝ}
   (hs:0 < s) (hb:0 < β) (hc:0≤ C) (hA:A=1-s*(β*C+δ)) (hB:B=1+s*δ)
   (he:A*l+B*u-2*k≤ β*E) (hh:6*E≤ C) {p t:ℝ}
   (ht:0≤ t) (ht':t≤1):
   test8 p s k l u A B C 1 t (t^7)≤ mix p 1 1+mix p 1 1-1-1:=by
 have hm:mix p 1 1=1:=by unfold mix;rw [show (1-p)*1^2+p*1^2=1 by (clear * -;grobner -abstractProof),Real.sqrt_one]
 have ht0:0≤ t-t^7:=sub_nonneg.mpr (by
   exact pow_le_of_le_one ht ht' (by decide:7 ≠ 0))
 have hv:t-t^7≤6*(1-t):=by
   have hl:=sub_nonneg.mpr ht'
   have h:0≤(1-t)^2*(6+5*t+4*t^2+3*t^3+2*t^4+t^5):=by positivity
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h
 rw [hm]
 unfold test8
 dsimp only
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-t)*hA+(1-t)*hB+s*(t-t^7)*he +
   s*β*(t-t^7)/6*hh+s*β*C/6*hv
abbrev lo_pair {p s k l u A B C δ β G E F R r t:ℝ}
   (hp:0 < p) (hp':p≤1/100) (hs:0 < s) (hb:0 < β) (hc:0≤ C)
   (hA:A=1-s*(β*C+δ)) (hB:B=1+s*δ) (hg:B*u-k=G)
   (he:A*l+B*u-2*k≤ β*E) (hh:6*E≤ C)
   (h1:-4*k*(p*(1-p))*β≤ F) (h2:-(199/50)*k*(p*(1-p))*β≤ F)
   (hR:s*(R+β*(p*(1-p))*(1+β)*C)≤2*β*(p*(1-p)))
   (h:Angular β C δ G E F R)
   (hr:0≤ r) (hrt:r≤ t) (ht':t≤1):
   A*hc8 s l r+B*hc8 s u t+s*C*(t^2-r^2) ≤
     hc8 s k (mix p r t)+hc8 s k (mix p t r):=by
 have ht:=hr.trans hrt
 obtain ⟨y,hy,hy',rfl⟩:∃ y:ℝ,0≤ y∧y≤1∧r=y*t:=by
   rcases ht.eq_or_lt with h|h
   · exact ⟨0,le_rfl,zero_le_one,by grind_linarith -abstractProof⟩
   exact ⟨r/t,by positivity,(div_le_one h).mpr hrt,(div_mul_cancel₀ r h.ne').symm⟩
 have H:test8 p s k l u A B C y t (t^7)≤ mix p y 1+mix p 1 y - y - 1:=by
   rcases hy'.eq_or_lt with hy1|hy1
   · subst y; exact lo_edge hs hb hc hA hB he hh ht ht'
   obtain ⟨v,q,hv,hv',hq,hn,hN,hqv,hd⟩:=lo_angle hp hp' hy hy1 hb
   exact loD hs hy hy' hv hq hn hqv hd hR
     (loV_bound hp hp' hs hy hy' hq hn ht ht' hA hB hg he h1 h2 hN)
     (h y v q t hy hy1 hv hv' hq.le ht ht' hN)
 have hp1:p≤1:=by grind_linarith -abstractProof
 have h₂:=(mix6 (y:=y) hp.le hp1).1
 have h₈:=mix8 (y:=y) hp.le hp1
 rw [(mix_scale p y ht).1,(mix_scale p y ht).2]
 unfold test8 at H
 dsimp only at H h₈
 unfold hc8
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) t*H+(1-s*k)*t^2*h₂ + s*k*t^8*h₈
end HalfOrder
namespace HalfOrder
abbrev Angular.combine {b c d g e f r C D G E F R a h:ℝ}
   (h₁:Angular b c d g e f r) (h₂:Angular b C D G E F R) (ha:0≤ a) (hh:0≤ h):
   Angular b (a*c+h*C) (a*d+h*D) (a*g+h*G) (a*e+h*E) (a*f+h*F) (a*r+h*R):=by
 intro y v q t hy hy' hv hv' hq ht ht' N he
 have u:=h₁ y v q t hy hy' hv hv' hq ht ht' he
 have w:=h₂ y v q t hy hy' hv hv' hq ht ht' he
 change (2*(1+y)+v*(1-y))*loV c d g e f y q N t (t^7)≤ N*(1+y)*(r+q*v*(1+b)*c) at u
 change (2*(1+y)+v*(1-y))*loV C D G E F y q N t (t^7)≤ N*(1+y)*(R+q*v*(1+b)*C) at w
 clear_value N
 have hV:loV (a*c+h*C) (a*d+h*D) (a*g+h*G) (a*e+h*E) (a*f+h*F) y q N t (t^7)=
     a*loV c d g e f y q N t (t^7)+h*loV C D G E F y q N t (t^7):=by
   unfold loV
   dsimp only
   generalize q*N=i
   generalize t-(1+y^2+y^4+y^6)*t^7=j
   generalize 1-(1+y)*t=k
   generalize q^2*y*(1+y)=l
   generalize 1-y*t=m
   generalize t-y^6*t^7=n
   generalize 1+y^2+y^4=o
   generalize 1+y=z
   (clear * -;grobner -abstractProof)
 rw [hV]
 generalize 2*(1+y)+v*(1-y)=J at u w ⊢
 generalize N*(1+y)=P at u w ⊢
 generalize q*v*(1+b)=Q at u w ⊢
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) a*u+h*w
lemma Angular.scale {b c d g e f r a:ℝ} (h:Angular b c d g e f r) (ha:0≤ a):
   Angular b (a*c) (a*d) (a*g) (a*e) (a*f) (a*r):=by
 simpa using h.combine h ha (le_refl (0:ℝ))
end HalfOrder
namespace HalfOrder
abbrev sec8 {z s x k l u H D M L c d g e f r V A B:ℝ}
   (hz:0 < z) (hz':z≤1/10) (hs:0 < s)
   (hez:z^2*(1-z^2)=s^2*(1+s/2)^2)
   (hx:0 < x) (hH:0 < H)
   (h₁:u-k=x*D) (h₂:l+u-2*k=x^2*M) (h₃:u-l=x*L)
   (ha:Angular (H*x/s) c d g e f r)
   (hc:0≤ c) (hV:0 < V) (ht:D*V=g-s*d*u)
   (hA:A=V-x*(H*x*c+s*d)) (hB:B=V+s*x*d)
   (h₄:s*(M*V+s*d*L-H*c*l)≤ e*H) (h₅:6*e≤ c)
   (h₆:-4*k*s*(1+s/2)^2*H*V≤ f) (h₇:-(199/50)*k*s*(1+s/2)^2*H*V≤ f)
   (h₈:r+(1+s/2)^2*H*x*(s+H*x)*c≤2*H*(1+s/2)^2*V)
   {y t:ℝ} (hy:0≤ y) (hyt:y≤ t) (ht':t≤1):
   A/V*hc8 s l y+B/V*hc8 s u t+s*(x/V*c)*(t^2-y^2) ≤
     hc8 s k (mix (z^2) y t)+hc8 s k (mix (z^2) t y):=by
 have hn:0≤ x/V:=by positivity
 refine lo_pair (by positivity) (by nlinarith («discharger»:=by clear * -;grobner -abstractProof)) hs (by positivity)
   (mul_nonneg hn hc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (ha.scale hn) hy hyt ht'
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hA
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hB
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) u*hB+V*h₁ + x*ht
 · field_simp
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) s*l*hA+s*u*hB+s*V*h₂ + s^2*x*d*h₃ + x^2*h₄
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) x/V*h₅
 · rw [hez];field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 4*h₆
 · rw [hez];field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 200*h₇
 · rw [hez];field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 4*h₈
abbrev sect {s x u H D c d g e f r C δ G E F R T t Q q w W V:ℝ}
   (h₀:Angular (H*x/s) c d g e f r) (h₁:Angular (H*x/s) C δ G E F R)
   (ht:t=g-s*d*u) (hT:T=G-s*δ*u)
   (hq:q=r+(1+s/2)^2*H*x*(s+H*x)*c) (hQ:Q=R+(1+s/2)^2*H*x*(s+H*x)*C)
   (hw:w=D*q-2*H*(1+s/2)^2*t) (hW:W=2*H*(1+s/2)^2*T-D*Q)
   (hv:V=T*q-t*Q) (h:0≤ w) (h':0≤ W):
   Angular (H*x/s) (W*c+w*C) (W*d+w*δ) (W*g+w*G) (W*e+w*E) (W*f+w*F) (W*r+w*R)∧
   D*V=W*g+w*G-s*(W*d+w*δ)*u∧
   W*r+w*R+(1+s/2)^2*H*x*(s+H*x)*(W*c+w*C)=2*H*(1+s/2)^2*V:=by
 refine ⟨h₀.combine h₁ h' h,?_,?_⟩
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) D*hv+W*ht+w*hT - t*hW - T*hw
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) q*hW+Q*hw - W*hq - w*hQ - 2*H*(1+s/2)^2*hv
end HalfOrder
namespace HalfOrder
def bump (r:ℝ):=r^2-r^8
lemma bump_span {r:ℝ} (h:0≤ r) (h':r≤1):
   0≤ bump r∧bump r≤6*(r-r^2):=by
 have h1:=sub_nonneg.mpr h'
 constructor
 · unfold bump
   exact sub_nonneg.mpr (pow_le_pow_of_le_one h h' (by decide))
 unfold bump
 have h2:0≤ r*(1-r)^2*(6+5*r+4*r^2+3*r^3+2*r^4+r^5):=by positivity
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [h2]
lemma hc8_scale {s k u L B r:ℝ} (hr:0≤ r) (hr':r≤1)
   (hB:B≤ L) (hB':B*(1+6*s*u)≤ L+6*s*k):
   B*hc8 s u r≤ L*(r-r^2)+s*k*bump r:=by
 obtain ⟨h,h'⟩:=bump_span hr hr'
 change B*((r-r^2)+s*u*bump r)≤ _
 have h0:=sub_nonneg.mpr h'
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (6*(r-r^2)-bump r)/6*hB+bump r/6*hB'
end HalfOrder
namespace HalfOrder
namespace Packed.Four.Fr
def Jet.Ok (p:At) (β:ℝ) (j:Jet):=
 Angular β (ev p j.c) (ev p j.d) (ev p j.g) (ev p j.e) (ev p j.f) (ev p j.r)
def Frame.valid (t:Frame) (p:At) (s z k:ℝ) (G H:ℝ→ ℝ):Prop:=
 0 < ev p t.v∧0≤ ev p t.a∧0≤ ev p t.b∧∀ y u:ℝ,0≤ y→ y≤ u→ u≤1 →
   ev p t.a/ev p t.v*G y+ev p t.b/ev p t.v*H u+s*(ev p t.c/ev p t.v)*(u^2-y^2) ≤
   hc8 s k (mix (z^2) y u)+hc8 s k (mix (z^2) u y)
def Sound (ck:Fr→ Bool):Prop:=
 ∀ p:At,∀ a:Fr,ck a=true→ 0≤ ev p a
end Packed.Four.Fr
end HalfOrder
namespace HalfOrder
private abbrev lo_flex {p s k l u A B C δ β G E F R r t:ℝ}
   (hp:0 < p) (hp':p≤1/100) (hs:0 < s) (hb:0 < β) (hc:0≤ C)
   (hA:A≤1-s*(β*C+δ)) (hB:B≤1+s*δ)
   (hA':A*(1+6*s*l)≤1-s*(β*C+δ)+6*s*(k+β*E-G))
   (hB':B*(1+6*s*u)≤1+s*δ+6*s*(k+G))
   (ha:0 < A) (_hh:0≤ B) (hh':0 < 1+s*δ)
   (hE:6*E≤ C)
   (h1:-4*k*(p*(1-p))*β≤ F) (h2:-(199/50)*k*(p*(1-p))*β≤ F)
   (hR:s*(R+β*(p*(1-p))*(1+β)*C)≤2*β*(p*(1-p)))
   (h:Angular β C δ G E F R)
   (hr:0≤ r) (hrt:r≤ t) (ht':t≤1) :
   A*hc8 s l r+B*hc8 s u t+s*C*(t^2-r^2) ≤
     hc8 s k (mix p r t)+hc8 s k (mix p t r):=by
 have h0:=ha.trans_le hA
 have h':=lo_pair hp hp' hs hb hc (rfl:(1-s*(β*C+δ))=_)
   (rfl:(1+s*δ)=_) (l:=(k+β*E-G)/(1-s*(β*C+δ)))
   (u:=(k+G)/(1+s*δ)) (by field_simp;(clear * -;grobner -abstractProof)) (by field_simp;exact le_of_eq (by (clear * -;grobner -abstractProof))) hE h1 h2 hR h hr hrt ht'
 have L:=hc8_scale hr (hrt.trans ht') hA hA'
 have U:=hc8_scale (hr.trans hrt) ht' hB hB'
 have aux (x y z:ℝ) (hx:0 < x):x*hc8 s (y/x) z=x*(z-z^2)+s*y*bump z:=by
   unfold hc8 bump;field_simp
 rw [aux _ _ _ h0,aux _ _ _ hh'] at h'
 linarith only [h',L,U]
end HalfOrder
namespace HalfOrder
set_option maxHeartbeats 1000000 in
private abbrev flex8 {z s x k l u H D M c d g e f r V A B a b:ℝ}
   (hz:0 < z) (hz':z≤1/10) (hs:0 < s)
   (hez:z^2*(1-z^2)=s^2*(1+s/2)^2)
   (hx:0 < x) (hH:0 < H)
   (h₁:u-k=x*D) (h₂:l+u-2*k=x^2*M)
   (ht:Angular (H*x/s) c d g e f r)
   (hc:0≤ c) (hV:0 < V) (ha:d≤ a) (hb:b≤ d)
   (hA:A=V-x*(H*x*c+s*a)) (hB:B=V+s*x*b)
   (hA':0 < A) (hB':0 < B)
   (h₃:6*(g-D*V+x*M*V-(H*x*c+s*a)*l)≤ a-d+6*H*x*(e/s))
   (h₄:6*(D*V+s*b*u-g)≤ d-b) (h₅:6*e≤ c)
   (h₆:-4*k*s*(1+s/2)^2*H*V≤ f) (h₇:-(199/50)*k*s*(1+s/2)^2*H*V≤ f)
   (h₈:r+(1+s/2)^2*H*x*(s+H*x)*c≤2*H*(1+s/2)^2*V)
   {y t:ℝ} (hy:0≤ y) (hyt:y≤ t) (ht':t≤1) :
   A/V*hc8 s l y+B/V*hc8 s u t+s*(x/V*c)*(t^2-y^2) ≤
     hc8 s k (mix (z^2) y t)+hc8 s k (mix (z^2) t y):=by
 have hn:0≤ x/V:=by positivity
 have hh:B/V≤1+s*(x/V*d):=by
   field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hB+s*x*hb
 refine lo_flex (by positivity) (by nlinarith) hs (by positivity)
   (mul_nonneg hn hc) ?_ hh ?_ ?_ (by positivity) (by positivity)
   (lt_of_lt_of_le (by positivity) hh) ?_ ?_ ?_ ?_ (ht.scale hn) hy hyt ht'
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hA+s*x*ha
 · field_simp at h₃ ⊢
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1+6*s*l)*hA+x*h₃+6*s*V*h₂-6*s*V*h₁
 · field_simp
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1+6*s*u)*hB+6*s*V*h₁+s*x*h₄
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) x/V*h₅
 · rw [hez];field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 4*h₆
 · rw [hez];field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 200*h₇
 · rw [hez];field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 4*h₈
end HalfOrder
namespace HalfOrder
namespace Packed.Four.Fr
lemma shortSlope (p:At) (m x s:Fr) :
   ev p (rk s (m+x))-ev p (rk s m)=ev p x*ev p (rkD s m x) ∧
   ev p (rk s (m-x))+ev p (rk s (m+x))-2*ev p (rk s m)=ev p x^2*ev p (rkM s m) ∧
   ev p (rk s (m+x))-ev p (rk s (m-x))=ev p x*ev p (rkL s m x):=by
 simp only [rkD,rkL,rkM,rk,mul_ev,sub_ev,add_ev,rat_ev,pow_ev,num_ev 2,num_ev 3]
 push_cast
 exact ⟨by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof)⟩

end Packed.Four.Fr
namespace Packed.Four.Fr
set_option maxHeartbeats 2200000 in
abbrev free_valid {m x s H V C a b W:Fr} {j l:Jet} {p:At} {z:ℝ} {ck:Fr→ Bool}
   (hck:Sound ck) (hz:0 < z) (hz':z≤1/10) (hs:0 < ev p s)
   (he:z^2*(1-z^2)=ev p s^2*(1+ev p s/2)^2)
   (hx:0 < ev p x) (hh:0 < ev p H)
   (hj:j.Ok p (ev p H*ev p x/ev p s)) (hl:l.Ok p (ev p H*ev p x/ev p s))
   (hc:ev p l.c=ev p j.c) (hJ:0 < ev p j.c)
   (hp:allPos ck (freeList m x s H V C a b W j l)=true) :
   (freeFrame x s H V C a b).valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 have q:∀ t ∈ freeList m x s H V C a b W j l, 0≤ ev p t :=
   fun t h => hck p t (List.all_eq_true.mp hp t h)
 simp only [freeList,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true] at q
 obtain ⟨hw,hi,hV,hA,hB,ha,hb,h₃,h₄,h₅,h₆,h₇,h₈⟩:=q
 have pos (f:Fr) (h:0≤ ev p (f-rat 1 1000000)):0 < ev p f:=by
   rw [sub_ev,rat_ev] at h
   exact lt_of_lt_of_le (by positivity) (sub_nonneg.mp h)
 replace hA:=pos _ hA
 replace hB:=pos _ hB
 replace hV:=pos _ hV
 rw [sub_ev] at hi
 have h:=(Angular.combine hj hl hi hw).scale (inv_nonneg.mpr hJ.le)
 rw [hc,show (ev p j.c)⁻¹*((ev p C-ev p W)*ev p j.c+ev p W*ev p j.c)=ev p C by field_simp;(clear * -;grobner -abstractProof)] at h
 obtain ⟨h1,h2,_⟩:=shortSlope p m x s
 refine ⟨hV,hA.le,hB.le,?_⟩
 intro y t hy hyt ht
 simp only [sub_ev,mul_ev,add_ev,pow_ev,rat_ev,num_ev 1,num_ev 2,num_ev 4,num_ev 6]
   at ha hb h₃ h₄ h₅ h₆ h₇ h₈
 push_cast at h₃ h₄ h₅ h₆ h₇ h₈
 change _ + ev p s*(ev p (x*C)/ev p V)*_≤ _
 rw [mul_ev,show ev p x*ev p C/ev p V=ev p x/ev p V*ev p C by (clear * -;grobner -abstractProof)]
 refine flex8 (a:=ev p a) (b:=ev p b) hz hz' hs he hx hh h1 h2 h (by grind_linarith -abstractProof) hV
   ?_ ?_ ?_ ?_ hA hB ?_ ?_ ?_ ?_ ?_ ?_ hy hyt ht
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) ha
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hb
 · simp only [freeFrame,mul_ev,sub_ev,add_ev]
 · simp only [freeFrame,mul_ev,add_ev]
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₃
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₄
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₅
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 4*h₆
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 200*h₇
 · field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 4*h₈
end Packed.Four.Fr
namespace Packed.Four.Fr
abbrev fTicket_ok {s m x H V C a b W:Fr} {j l:Jet} {ck:Fr→ Bool} {p:At} {z:ℝ} {n:ℕ}
   (hck:Sound ck) (hz:0 < z) (hz':z≤1/10) (hs:0 < ev p s)
   (he:z^2*(1-z^2)=ev p s^2*(1+ev p s/2)^2)
   (hx:0 < ev p x) (hh:0 < ev p H)
   (hj:j.Ok p (ev p H*ev p x/ev p s)) (hl:l.Ok p (ev p H*ev p x/ev p s))
   (h:(fTicket s m x H V C a b W j l ck n).ok= true) :
   (fTicket s m x H V C a b W j l ck n).frame.valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 simp only [fTicket,allPos,List.all_cons,Bool.and_eq_true] at h
 have H₀:=hck p _ h.1
 have H₁:=hck p _ h.2.1
 have H₂:=hck p _ h.2.2.1
 rw [sub_ev,pow_ev] at H₀
 rw [sub_ev] at H₁ H₂
 exact free_valid hck hz hz' hs he hx hh hj hl
   (le_antisymm (sub_nonneg.mp H₂) (sub_nonneg.mp H₁))
   (lt_of_lt_of_le (pow_pos hs 2) (sub_nonneg.mp H₀)) h.2.2.2

lemma knot_ok {p:At} {j l:Jet} {a b:Fr} {β:ℝ}
   (hj:j.Ok p β) (hl:l.Ok p β) (ha:0≤ ev p a) (hb:0≤ ev p b) :
   (knotJet j l a b).Ok p β:=by
 unfold Jet.Ok at *
 simp only [knotJet,add_ev,mul_ev]
 exact hj.combine hl ha hb



set_option maxHeartbeats 1300000 in
abbrev shortValid {p:At} {m x s H:Fr} {z:ℝ} {j:Jet} {ck:Fr→ Bool}
   (hck:Sound ck)
   (hz:0 < z) (hz':z≤1/10) (hs:0 < ev p s)
   (he:z^2*(1-z^2)=ev p s^2*(1+ev p s/2)^2)
   (hx:0 < ev p x) (hH:0 < ev p H)
   (hj:j.Ok p (ev p H*ev p x/ev p s))
   (hp:allPos ck (shortList s m x H j)=true) :
   (shortFrame s m x H j).valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 have q:∀ a ∈ shortList s m x H j,0≤ ev p a:=by
   exact fun a h => hck p a (List.all_eq_true.mp hp a h)
 simp only [shortList,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true] at q
 obtain ⟨hD,hC,h₅,hV,hA,hB,h₄,h₆,h₇,h₈⟩:=q
 rw [sub_ev,pow_ev] at hV
 have hv:=lt_of_lt_of_le (pow_pos hs 5) (sub_nonneg.mp hV)
 refine ⟨hv,hA,hB,?_⟩
 intro y t hy hyt ht
 obtain ⟨h₁,h₂,h₃⟩:=shortSlope p m x s
 unfold Jet.Ok at hj
 have h:=hj.scale hD
 simp only [mul_ev,sub_ev,add_ev,pow_ev,rat_ev,num_ev 1,num_ev 2,num_ev 4,num_ev 6] at h₄ h₅ h₆ h₇ h₈
 push_cast at h₄ h₅ h₆ h₇ h₈
 change ev p (shortFrame s m x H j).a/_*_+ev p (shortFrame s m x H j).b/_*_+
   ev p s*(ev p (x*rkD s m x*j.c)/ev p (shortFrame s m x H j).v)*_≤ _
 rw [mul_ev,mul_ev,mul_assoc (ev p x),show ev p x*(ev p (rkD s m x)*ev p j.c)/ev p (shortFrame s m x H j).v=
   ev p x/ev p (shortFrame s m x H j).v*(ev p (rkD s m x)*ev p j.c) by simp only [div_eq_mul_inv];(clear * -;grobner -abstractProof)]
 refine sec8 hz hz' hs he hx hH h₁ h₂ h₃ h (mul_nonneg hD hC) hv ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hy hyt ht
 · simp only [shortFrame,mul_ev,sub_ev]; (clear * -;grobner -abstractProof)
 · simp only [shortFrame,mul_ev,add_ev,sub_ev]; (clear * -;grobner -abstractProof)
 · simp only [shortFrame,mul_ev,add_ev,sub_ev]; (clear * -;grobner -abstractProof)
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₄
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) ev p (rkD s m x)*h₅
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₆
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₇
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₈
lemma miniTicket_ok {s m x H a b:Fr} {j l:Jet} {ck:Fr→ Bool} {p:At} {z:ℝ} {n:ℕ}
   (hck:Sound ck) (hz:0 < z) (hz':z≤1/10) (hs:0 < ev p s)
   (he:z^2*(1-z^2)=ev p s^2*(1+ev p s/2)^2)
   (hx:0 < ev p x) (hh:0 < ev p H)
   (hj:j.Ok p (ev p H*ev p x/ev p s)) (hl:l.Ok p (ev p H*ev p x/ev p s))
   (h:(miniTicket s m x H a b j l ck n).ok= true) :
   (miniTicket s m x H a b j l ck n).frame.valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 simp only [miniTicket,Bool.and_eq_true] at h
 exact shortValid hck hz hz' hs he hx hh
   (knot_ok hj hl (hck p _ h.1.1) (hck p _ h.1.2)) h.2
lemma positive (k a b d:ℕ):Sound (site k a b d):=by
 intro p u h
 unfold site at h
 split at h
 · exact pos_ok p h
 have g:=pos_ok p h
 rw [add_ev,show ev p (upZ (a-1) (b-1))=0 by
   change ((0:ℕ):ℝ)/_=0
   simp] at g
 simpa only [add_zero] using g
end Packed.Four.Fr
end HalfOrder
namespace HalfOrder
open scoped BigOperators
open OMA.S_arxiv_2410_10147
def avg {n:ℕ} (g:Cube n→ ℝ):ℝ:=
 (2:ℝ) ^ (-(n:ℤ)) * ∑ x:Cube n,g x
lemma two_zpow_neg_pos (n:ℕ):(0:ℝ) < (2:ℝ) ^ (-(n:ℤ)):=by
 positivity
lemma two_zpow_neg_mul_card (n:ℕ):
   (2:ℝ) ^ (-(n:ℤ))*(Fintype.card (Cube n):ℝ)=1:=by
 simp only [Cube,Fintype.card_pi,Fintype.card_bool,Finset.prod_const,Finset.card_univ,
   Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
 rw [zpow_neg,zpow_natCast,inv_mul_cancel₀ (by positivity)]
lemma avg_add {n:ℕ} (g h:Cube n→ ℝ):
   avg (fun x=>g x+h x)= avg g+avg h:=by
 simp only [avg,Finset.sum_add_distrib,mul_add]
lemma avg_sub {n:ℕ} (g h:Cube n→ ℝ):
   avg (fun x=>g x - h x)= avg g - avg h:=by
 simp only [avg,Finset.sum_sub_distrib,mul_sub]
lemma avg_const_mul {n:ℕ} (c:ℝ) (g:Cube n→ ℝ):
   avg (fun x=>c*g x)= c*avg g:=by
 simp only [avg,← Finset.mul_sum]
 (clear * -;grobner -abstractProof)
lemma avg_const {n:ℕ} (c:ℝ):avg (fun _:Cube n=>c)= c:=by
 simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
 rw [← mul_assoc,mul_comm ((2:ℝ) ^ (-(n:ℤ))),mul_assoc]
 have h:=two_zpow_neg_mul_card n
 rw [mul_comm] at h
 calc (Fintype.card (Cube n):ℝ)*((2:ℝ) ^ (-(n:ℤ))*c)
    =((Fintype.card (Cube n):ℝ)*(2:ℝ) ^ (-(n:ℤ)))*c:=by (clear * -;grobner -abstractProof)
   _=1*c:=by rw [h]
   _= c:=one_mul c
lemma avg_nonneg {n:ℕ} {g:Cube n→ ℝ} (hg:∀ x,0≤ g x):0≤ avg g:=
 mul_nonneg (le_of_lt (two_zpow_neg_pos n)) (Finset.sum_nonneg fun x _=>hg x)
lemma avg_mono {n:ℕ} {g h:Cube n→ ℝ} (hgh:∀ x,g x≤ h x):
   avg g≤ avg h:=
 mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _=>hgh x)
   (le_of_lt (two_zpow_neg_pos n))
def kernel {n:ℕ} (ρ:ℝ) (x y:Cube n):ℝ:=
 ∏ i:Fin n,if y i= x i then (1 + ρ) / 2 else (1 - ρ) / 2
def T {n:ℕ} (ρ:ℝ) (g:Cube n→ ℝ) (x:Cube n):ℝ:=
 ∑ y:Cube n,g y*kernel ρ x y
lemma noise_eq_T {n:ℕ} (ρ:ℝ) (f:Cube n→ Bool) (x:Cube n):
   noise ρ f x= T ρ (fun y=>if f y then (1:ℝ) else 0) x:=rfl
lemma kernel_nonneg {n:ℕ} {ρ:ℝ} (hρ1:-1≤ ρ) (hρ2:ρ≤1) (x y:Cube n):
   0≤ kernel ρ x y:=by
 refine Finset.prod_nonneg fun i _=>?_
 split_ifs<;>grind_linarith -abstractProof
lemma sum_kernel_eq_one {n:ℕ} (ρ:ℝ) (x:Cube n):
   ∑ y:Cube n,kernel ρ x y=1:=by
 simp only [kernel]
 rw [← Fintype.prod_sum (fun (i:Fin n) (b:Bool)=>
   if b= x i then (1 + ρ) / 2 else (1 - ρ) / 2)]
 refine Finset.prod_eq_one fun i _=>?_
 cases hxi:x i<;>simp<;>(clear * -;grobner -abstractProof)
lemma T_add {n:ℕ} (ρ:ℝ) (g h:Cube n→ ℝ) (x:Cube n):
   T ρ (fun y=>g y+h y) x= T ρ g x+T ρ h x:=by
 simp only [T,add_mul,Finset.sum_add_distrib]
lemma T_sub {n:ℕ} (ρ:ℝ) (g h:Cube n→ ℝ) (x:Cube n):
   T ρ (fun y=>g y - h y) x= T ρ g x - T ρ h x:=by
 simp only [T,sub_mul,Finset.sum_sub_distrib]
lemma T_const_mul {n:ℕ} (ρ c:ℝ) (g:Cube n→ ℝ) (x:Cube n):
   T ρ (fun y=>c*g y) x= c*T ρ g x:=by
 simp only [T,mul_assoc,← Finset.mul_sum]
lemma T_const {n:ℕ} (ρ c:ℝ) (x:Cube n):
   T ρ (fun _=>c) x= c:=by
 simp only [T,← Finset.mul_sum,sum_kernel_eq_one,mul_one]
lemma T_sum {n:ℕ} {ι:Type*} (s:Finset ι) (ρ:ℝ)
   (F:ι→ Cube n→ ℝ) (x:Cube n):
   T ρ (fun y=>∑ a ∈ s,F a y) x= ∑ a ∈ s,T ρ (F a) x:=by
 simp only [T,Finset.sum_mul]
 rw [Finset.sum_comm]
lemma noise_nonneg {n:ℕ} {ρ:ℝ} (hρ0:0≤ ρ) (hρ1:ρ≤1)
   (f:Cube n→ Bool) (x:Cube n):0≤ noise ρ f x:=by
 rw [noise_eq_T]
 refine Finset.sum_nonneg fun y _=>mul_nonneg ?_ (kernel_nonneg (by grind_linarith -abstractProof) hρ1 x y)
 dsimp only; split_ifs<;>norm_num
lemma noise_le_one {n:ℕ} {ρ:ℝ} (hρ0:0≤ ρ) (hρ1:ρ≤1)
   (f:Cube n→ Bool) (x:Cube n):noise ρ f x≤1:=by
 rw [noise_eq_T]
 calc ∑ y:Cube n,(if f y then (1:ℝ) else 0)*kernel ρ x y
    ≤ ∑ y:Cube n,1*kernel ρ x y:=by
       refine Finset.sum_le_sum fun y _=>mul_le_mul_of_nonneg_right ?_
         (kernel_nonneg (by grind_linarith -abstractProof) hρ1 x y)
       split_ifs<;>norm_num
   _=1:=by simp [sum_kernel_eq_one]
lemma noise_not {n:ℕ} (ρ:ℝ) (f:Cube n→ Bool) (x:Cube n):
   noise ρ (fun y=>!f y) x=1 - noise ρ f x:=by
 rw [noise_eq_T,noise_eq_T]
 have h1:(fun y:Cube n=>if !f y then (1:ℝ) else 0) =
     (fun y=>1 - (if f y then (1:ℝ) else 0)):=by
   ext y; cases f y<;>norm_num
 rw [h1,T_sub,T_const]
abbrev balanced_not {n:ℕ} {f:Cube n→ Bool} (hf:Balanced f):
   Balanced (fun y=>!f y):=by
 unfold OMA.S_arxiv_2410_10147.Balanced at hf ⊢
 have hdisj:Disjoint (Finset.univ.filter fun x:Cube n=>f x= true)
     (Finset.univ.filter fun x:Cube n=>(!f x)= true):=by
   rw [Finset.disjoint_filter]
   intro x _ h1 h2; simp [h1] at h2
 have hunion:(Finset.univ.filter fun x:Cube n=>f x= true) ∪
     (Finset.univ.filter fun x:Cube n=>(!f x)= true)= Finset.univ:=by
   ext x; simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
   cases f x<;>simp
 have hcard:(Finset.univ.filter fun x:Cube n=>f x= true).card +
     (Finset.univ.filter fun x:Cube n=>(!f x)= true).card=2 ^ n:=by
   rw [← Finset.card_union_of_disjoint hdisj,hunion,Finset.card_univ]
   simp [Cube]
 dsimp only
 omega
lemma stabSym_eq_add {n:ℕ} (ρ:ℝ) (f:Cube n→ Bool):
   stabSym ρ f= stab ρ f+stab ρ (fun y=>!f y):=by
 unfold stabSym stab
 simp only [← noise_not,Finset.sum_add_distrib,mul_add]
lemma not_dictator {n:ℕ} (k:Fin n) (s:Bool):
   (fun x:Cube n=>!(x k == s))=(fun x:Cube n=>x k == !s):=by
 ext x; cases x k<;>cases s<;>rfl
lemma stab_eq_avg {n:ℕ} (ρ:ℝ) (f:Cube n→ Bool):
   stab ρ f= avg (fun x=>Φ (noise ρ f x)):=rfl
abbrev balanced_avg_indicator {n:ℕ} {f:Cube n→ Bool} (hf:Balanced f):
   avg (fun x:Cube n=>if f x then (1:ℝ) else 0)=1 / 2:=by
 unfold avg
 have hsum:(∑ x:Cube n,if f x then (1:ℝ) else 0) =
     ((Finset.univ.filter fun x:Cube n=>f x= true).card:ℝ):=by
   rw [Finset.sum_boole]
 rw [hsum]
 have hbal:(2:ℝ)*((Finset.univ.filter fun x:Cube n=>f x= true).card:ℝ) =
     (2:ℝ) ^ n:=by
   exact_mod_cast hf
 have hcast:((Finset.univ.filter fun x:Cube n=>f x= true).card:ℝ) =
     (2:ℝ) ^ n / 2:=by grind_linarith -abstractProof
 rw [hcast,zpow_neg,zpow_natCast]
 have hpos:(2:ℝ) ^ n ≠ 0:=by positivity
 field_simp [hpos]
abbrev avg_T {n:ℕ} (ρ:ℝ) (g:Cube n→ ℝ):
   avg (T ρ g)= avg g:=by
 unfold avg T
 congr 1
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun y _=>?_
 rw [← Finset.mul_sum]
 have hsym:∀ x:Cube n,kernel ρ x y= kernel ρ y x:=fun x=>by
   unfold kernel
   refine Finset.prod_congr rfl fun i _=>?_
   by_cases h:y i= x i
   · simp [h]
   · have h':x i ≠ y i:=Ne.symm h
     simp [h,h']
 simp_rw [hsym]
 rw [sum_kernel_eq_one,mul_one]
lemma stab_eq_one_sub_two_avg_sqrt {n:ℕ} (ρ:ℝ) {f:Cube n→ Bool} (hf:Balanced f):
   stab ρ f=1 - 2*avg (fun x=>Real.sqrt (noise ρ f x)):=by
 rw [stab_eq_avg]
 have h1:(fun x:Cube n=>Φ (noise ρ f x)) =
     fun x=>2*noise ρ f x - 2*Real.sqrt (noise ρ f x):=rfl
 have hnoise:noise ρ f= T ρ (fun y=>if f y then (1:ℝ) else 0):=rfl
 rw [h1,avg_sub,avg_const_mul,avg_const_mul,hnoise,avg_T,balanced_avg_indicator hf]
 (clear * -;grobner -abstractProof)
def bit (b:Bool):ℝ:=if b then 1 else -1
lemma bit_sq (b:Bool):(bit b) ^ 2=1:=by
 cases b<;>norm_num [bit]
lemma bit_not (b:Bool):bit (!b)= -bit b:=by
 cases b<;>norm_num [bit]
lemma bit_mul_bit_self (b:Bool):bit b*bit b=1:=by
 cases b<;>norm_num [bit]
def chi {n:ℕ} (S:Finset (Fin n)) (x:Cube n):ℝ:=
 ∏ i ∈ S,bit (x i)
def fhat {n:ℕ} (g:Cube n→ ℝ) (S:Finset (Fin n)):ℝ:=
 avg (fun x=>g x*chi S x)
lemma chi_empty {n:ℕ} (x:Cube n):chi (∅:Finset (Fin n)) x=1:=by
 simp [chi]
lemma chi_singleton {n:ℕ} (k:Fin n) (x:Cube n):
   chi ({k}:Finset (Fin n)) x= bit (x k):=by
 simp [chi]
abbrev chi_mul {n:ℕ} (S U:Finset (Fin n)) (x:Cube n):
   chi S x*chi U x= chi (symmDiff S U) x:=by
 unfold chi
 have hS:S=(S \ U) ∪ (S ∩ U):=(Finset.sdiff_union_inter S U).symm
 have hU:U=(U \ S) ∪ (S ∩ U):=by
   rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter U S).symm
 have h1:Disjoint (S \ U) (S ∩ U):=Finset.disjoint_sdiff_inter S U
 have h2:Disjoint (U \ S) (S ∩ U):=by
   rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter U S
 have h3:Disjoint (S \ U) (U \ S):=
   Finset.disjoint_left.mpr fun i h1 h2=>(Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
 have hprodS:(∏ i ∈ S,bit (x i))=(∏ i ∈ S \ U,bit (x i))*(∏ i ∈ S ∩ U,bit (x i)):=by
   conv_lhs=>rw [hS]
   exact Finset.prod_union h1
 have hprodU:(∏ i ∈ U,bit (x i))=(∏ i ∈ U \ S,bit (x i))*(∏ i ∈ S ∩ U,bit (x i)):=by
   conv_lhs=>rw [hU]
   exact Finset.prod_union h2
 rw [hprodS,hprodU]
 have hsq:(∏ i ∈ S ∩ U,bit (x i))*(∏ i ∈ S ∩ U,bit (x i))=1:=by
   rw [← Finset.prod_mul_distrib]
   exact Finset.prod_eq_one fun i _=>bit_mul_bit_self (x i)
 calc ((∏ i ∈ S \ U,bit (x i))*(∏ i ∈ S ∩ U,bit (x i))) *
       ((∏ i ∈ U \ S,bit (x i))*(∏ i ∈ S ∩ U,bit (x i)))
    =(∏ i ∈ S \ U,bit (x i))*(∏ i ∈ U \ S,bit (x i)) *
       ((∏ i ∈ S ∩ U,bit (x i))*(∏ i ∈ S ∩ U,bit (x i))):=by (clear * -;grobner -abstractProof)
   _=(∏ i ∈ S \ U,bit (x i))*(∏ i ∈ U \ S,bit (x i)):=by rw [hsq,mul_one]
   _= ∏ i ∈ (S \ U) ∪ (U \ S),bit (x i):=(Finset.prod_union h3).symm
   _= ∏ i ∈ symmDiff S U,bit (x i):=by rw [Finset.symmDiff_def]
abbrev avg_chi {n:ℕ} (S:Finset (Fin n)):
   avg (chi S)= if S= ∅ then 1 else 0:=by
 by_cases hS:S= ∅
 · subst hS
   simp only [↓reduceIte]
   have h1:chi (∅:Finset (Fin n))= fun _=>1:=funext chi_empty
   rw [h1,avg_const]
 · simp only [hS,↓reduceIte]
   unfold avg
   have hsum:(∑ x:Cube n,chi S x)=0:=by
     have hrew:∀ x:Cube n,chi S x= ∏ i:Fin n,(if i ∈ S then bit (x i) else 1):=by
       intro x; unfold chi; rw [Finset.prod_ite_mem,Finset.univ_inter]
     simp_rw [hrew]
     rw [← Fintype.prod_sum (fun (i:Fin n) (b:Bool)=>if i ∈ S then bit b else 1)]
     obtain ⟨i₀,hi₀⟩:=Finset.nonempty_iff_ne_empty.mpr hS
     refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
     simp [hi₀,bit]
   rw [hsum,mul_zero]
lemma avg_chi_mul {n:ℕ} (S U:Finset (Fin n)):
   avg (fun x=>chi S x*chi U x)= if S= U then 1 else 0:=by
 have h1:(fun x:Cube n=>chi S x*chi U x)= chi (symmDiff S U):=funext (chi_mul S U)
 rw [h1,avg_chi]
 by_cases h:S= U
 · subst h; simp
 · have hne:symmDiff S U ≠ ∅:=by
     intro heq
     have:symmDiff S U= ⊥:=heq
     exact h (symmDiff_eq_bot.mp this)
   simp [h,hne]
abbrev sum_chi_mul_chi {n:ℕ} (x y:Cube n):
   (∑ S:Finset (Fin n),chi S y*chi S x)= if y= x then (2:ℝ) ^ n else 0:=by
 have hprod:∀ S:Finset (Fin n),chi S y*chi S x =
     ∏ i ∈ S,(bit (y i)*bit (x i)):=fun S=>by
   unfold chi; rw [← Finset.prod_mul_distrib]
 simp_rw [hprod]
 have hpow:(∑ S:Finset (Fin n),∏ i ∈ S,(bit (y i)*bit (x i))) =
     ∏ i:Fin n,(bit (y i)*bit (x i)+1):=by
   rw [Finset.prod_add_one (f:=fun i:Fin n=>bit (y i)*bit (x i))]
   rfl
 rw [hpow]
 by_cases hyx:y= x
 · subst hyx
   simp only [↓reduceIte]
   have hterm:∀ i:Fin n,bit (y i)*bit (y i)+(1:ℝ)=2:=fun i=>by
     rw [bit_mul_bit_self]; norm_num
   simp_rw [hterm]
   simp
 · simp only [hyx,↓reduceIte]
   have hne:∃ i:Fin n,y i ≠ x i:=by
     by_contra hall
     push Not at hall
     exact hyx (funext hall)
   obtain ⟨i₀,hi₀⟩:=hne
   refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
   cases hyi:y i₀<;>cases hxi:x i₀<;>simp_all [bit]
abbrev fourier_expansion {n:ℕ} (g:Cube n→ ℝ) (x:Cube n):
   g x= ∑ S:Finset (Fin n),fhat g S*chi S x:=by
 unfold fhat avg
 simp_rw [mul_assoc,Finset.sum_mul,← Finset.mul_sum]
 rw [Finset.sum_comm]
 have h1:∀ y:Cube n,
     (∑ S:Finset (Fin n),g y*chi S y*chi S x) =
     g y*(if y= x then (2:ℝ) ^ n else 0):=fun y=>by
   simp_rw [mul_assoc]
   rw [← Finset.mul_sum,sum_chi_mul_chi]
 simp_rw [h1]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
 rw [zpow_neg,zpow_natCast]
 have hpos:(2:ℝ) ^ n ≠ 0:=by positivity
 field_simp [hpos]
abbrev fhat_linear_comb {n:ℕ} (c:Finset (Fin n)→ ℝ) (U:Finset (Fin n)):
   fhat (fun x=>∑ S:Finset (Fin n),c S*chi S x) U= c U:=by
 unfold fhat
 have h1:(fun x:Cube n=>(∑ S:Finset (Fin n),c S*chi S x)*chi U x) =
     fun x=>∑ S:Finset (Fin n),c S*(chi S x*chi U x):=by
   ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _=>by (clear * -;grobner -abstractProof)
 rw [h1]
 unfold avg
 rw [Finset.sum_comm,Finset.mul_sum]
 have h2:∀ S:Finset (Fin n),
     (2:ℝ) ^ (-(n:ℤ)) * ∑ x:Cube n,c S*(chi S x*chi U x) =
     c S*(if S= U then 1 else 0):=fun S=>by
   rw [← Finset.mul_sum,← mul_assoc,mul_comm ((2:ℝ) ^ (-(n:ℤ))),mul_assoc]
   exact congrArg (c S * ·) (avg_chi_mul S U)
 simp_rw [h2]
 simp
abbrev avg_mul_eq_sum_fhat {n:ℕ} (g h:Cube n→ ℝ):
   avg (fun x=>g x*h x)= ∑ S:Finset (Fin n),fhat g S*fhat h S:=by
 have hrew:(fun x:Cube n=>g x*h x) =
     fun x=>∑ S:Finset (Fin n),fhat g S*(h x*chi S x):=by
   ext x
   conv_lhs=>rw [fourier_expansion g x]
   rw [Finset.sum_mul]
   refine Finset.sum_congr rfl fun S _=>by (clear * -;grobner -abstractProof)
 rw [hrew]
 unfold avg
 rw [Finset.sum_comm,Finset.mul_sum]
 refine Finset.sum_congr rfl fun S _=>?_
 rw [← Finset.mul_sum,← mul_assoc,mul_comm ((2:ℝ) ^ (-(n:ℤ))),mul_assoc]
 rfl
lemma parseval {n:ℕ} (g:Cube n→ ℝ):
   avg (fun x=>(g x) ^ 2)= ∑ S:Finset (Fin n),(fhat g S) ^ 2:=by
 have h:=avg_mul_eq_sum_fhat g g
 simp_rw [sq] at h ⊢
 exact h
abbrev T_chi {n:ℕ} (ρ:ℝ) (S:Finset (Fin n)) (x:Cube n):
   T ρ (chi S) x= ρ ^ S.card*chi S x:=by
 unfold T chi kernel
 have hrew:∀ y:Cube n,
     (∏ i ∈ S,bit (y i))*(∏ i:Fin n,if y i= x i then (1 + ρ) / 2 else (1 - ρ) / 2) =
     ∏ i:Fin n,(if i ∈ S then bit (y i) else 1) *
       (if y i= x i then (1 + ρ) / 2 else (1 - ρ) / 2):=fun y=>by
   rw [Finset.prod_mul_distrib,Finset.prod_ite_mem,Finset.univ_inter]
 simp_rw [hrew]
 rw [← Fintype.prod_sum (fun (i:Fin n) (b:Bool)=>
   (if i ∈ S then bit b else 1)*(if b= x i then (1 + ρ) / 2 else (1 - ρ) / 2))]
 have hfac:∀ i:Fin n,
     (∑ b:Bool,(if i ∈ S then bit b else 1) *
       (if b= x i then (1 + ρ) / 2 else (1 - ρ) / 2)) =
     if i ∈ S then ρ * bit (x i) else 1:=fun i=>by
   by_cases hi:i ∈ S
   · simp only [hi,↓reduceIte,Fintype.sum_bool]
     cases hxi:x i<;>simp [bit]<;>(clear * -;grobner -abstractProof)
   · simp only [hi,↓reduceIte,one_mul,Fintype.sum_bool]
     cases hxi:x i<;>simp<;>(clear * -;grobner -abstractProof)
 simp_rw [hfac]
 rw [Finset.prod_ite_mem,Finset.univ_inter,Finset.prod_mul_distrib,Finset.prod_const]
lemma T_fourier {n:ℕ} (ρ:ℝ) (g:Cube n→ ℝ) (x:Cube n):
   T ρ g x= ∑ S:Finset (Fin n),ρ ^ S.card*fhat g S*chi S x:=by
 have h1:g= fun y=>∑ S:Finset (Fin n),fhat g S*chi S y:=
   funext (fourier_expansion g)
 conv_lhs=>rw [h1]
 rw [T_sum]
 refine Finset.sum_congr rfl fun S _=>?_
 rw [T_const_mul,T_chi]
 (clear * -;grobner -abstractProof)
lemma fhat_T {n:ℕ} (ρ:ℝ) (g:Cube n→ ℝ) (S:Finset (Fin n)):
   fhat (T ρ g) S= ρ ^ S.card*fhat g S:=by
 have h1:T ρ g= fun x=>∑ U:Finset (Fin n),(ρ ^ U.card*fhat g U)*chi U x:=
   funext (T_fourier ρ g)
 rw [h1,fhat_linear_comb]
lemma dictator_eq_fourier {n:ℕ} (k:Fin n) (s:Bool) (y:Cube n):
   (if (y k == s) then (1:ℝ) else 0) =
     (1 / 2:ℝ)+(bit s / 2)*chi ({k}:Finset (Fin n)) y:=by
 rw [chi_singleton]
 cases y k<;>cases s<;>norm_num [bit]
lemma noise_dictator {n:ℕ} (ρ:ℝ) (k:Fin n) (s:Bool) (x:Cube n):
   noise ρ (fun y=>y k == s) x =
     if x k= s then (1 + ρ) / 2 else (1 - ρ) / 2:=by
 rw [noise_eq_T]
 have h1:(fun y:Cube n=>if (y k == s) then (1:ℝ) else 0) =
     fun y=>(1 / 2:ℝ)+(bit s / 2)*chi ({k}:Finset (Fin n)) y:=
   funext (dictator_eq_fourier k s)
 rw [h1,T_add,T_const,T_const_mul,T_chi,Finset.card_singleton,pow_one,chi_singleton]
 cases x k<;>cases s<;>simp [bit]<;>(clear * -;grobner -abstractProof)
lemma avg_dictator_fn {n:ℕ} (k:Fin n) (s:Bool) (v₁ v₂:ℝ):
   avg (fun x:Cube n=>if x k= s then v₁ else v₂)=(v₁ + v₂) / 2:=by
 have h1:(fun x:Cube n=>if x k= s then v₁ else v₂) =
     fun x=>(v₁ + v₂) / 2+((v₁ - v₂) / 2*bit s)*chi ({k}:Finset (Fin n)) x:=by
   ext x; rw [chi_singleton]; cases x k<;>cases s<;>simp [bit]<;>(clear * -;grobner -abstractProof)
 rw [h1,avg_add,avg_const,avg_const_mul,avg_chi]
 simp
lemma stab_dictator {n:ℕ} (ρ:ℝ) (k:Fin n) (s:Bool):
   stab ρ (fun x=>x k == s) =
     1 - (Real.sqrt ((1 + ρ) / 2)+Real.sqrt ((1 - ρ) / 2)):=by
 rw [stab_eq_avg]
 have h1:(fun x:Cube n=>Φ (noise ρ (fun y=>y k == s) x)) =
     fun x=>if x k= s then Φ ((1 + ρ) / 2) else Φ ((1 - ρ) / 2):=by
   ext x; rw [noise_dictator]; split_ifs<;>rfl
 rw [h1,avg_dictator_fn]
 unfold Φ
 (clear * -;grobner -abstractProof)
abbrev stab_zero_le {n:ℕ} {f:Cube n→ Bool} (hf:Balanced f)
   (k:Fin n) (s:Bool):
   stab 0 f≤ stab 0 (fun x=>x k == s):=by
 rw [stab_dictator,stab_eq_one_sub_two_avg_sqrt 0 hf]
 have hn:∀ x:Cube n,noise 0 f x=1 / 2:=fun x=>by
   rw [noise_eq_T]
   unfold T kernel
   have hk:∀ y:Cube n,
       (∏ i:Fin n,if y i= x i then (1+(0:ℝ)) / 2 else (1 - 0) / 2) =
       (2:ℝ) ^ (-(n:ℤ)):=fun y=>by
     have hterm:∀ i:Fin n,
         (if y i= x i then (1+(0:ℝ)) / 2 else (1 - 0) / 2)=(2:ℝ)⁻¹:=fun i=>by
       split_ifs<;>norm_num
     simp_rw [hterm]
     rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,zpow_neg,zpow_natCast,inv_pow]
   simp_rw [hk,← Finset.sum_mul]
   rw [mul_comm]
   exact balanced_avg_indicator hf
 simp_rw [hn,avg_const]
 norm_num
 grind_linarith -abstractProof
abbrev stab_one_le {n:ℕ} {f:Cube n→ Bool} (hf:Balanced f)
   (k:Fin n) (s:Bool):
   stab 1 f≤ stab 1 (fun x=>x k == s):=by
 rw [stab_dictator,stab_eq_one_sub_two_avg_sqrt 1 hf]
 have hn:∀ x:Cube n,noise 1 f x= if f x then (1:ℝ) else 0:=fun x=>by
   rw [noise_eq_T]
   unfold T kernel
   have hk:∀ y:Cube n,
       (∏ i:Fin n,if y i= x i then (1+(1:ℝ)) / 2 else (1 - 1) / 2) =
       if y= x then 1 else 0:=fun y=>by
     by_cases hyx:y= x
     · subst hyx; simp
     · simp only [hyx,↓reduceIte]
       have hne:∃ i:Fin n,y i ≠ x i:=by
         by_contra hall; push Not at hall; exact hyx (funext hall)
       obtain ⟨i₀,hi₀⟩:=hne
       refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
       simp [hi₀]
   simp_rw [hk]
   simp
 have hsq:∀ x:Cube n,Real.sqrt (noise 1 f x)= if f x then (1:ℝ) else 0:=fun x=>by
   rw [hn]; split_ifs<;>norm_num
 simp_rw [hsq,balanced_avg_indicator hf]
 norm_num
open Filter Topology
abbrev continue_left {F:ℝ→ ℝ} {a b:ℝ} (hab:a≤ b)
   (hc:ContinuousOn F (Set.Icc a b)) (hb:0≤ F b)
   (hs:∀ r ∈ Set.Icc a b,F r=0→ ∃ y < (0:ℝ),HasDerivAt F y r):
   0≤ F a:=by
 by_contra! ha
 let K:=Set.Icc a b ∩ F ⁻¹' Set.Ici (0:ℝ)
 have hK:IsCompact K:=isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) Set.inter_subset_left
 obtain ⟨r,hr,hl⟩:=hK.exists_isLeast ⟨b,⟨hab,le_rfl⟩,hb⟩
 have h0:0≤ F r:=hr.2
 have har:a < r:=hr.1.1.lt_of_ne (fun e=>by rw [e] at ha; grind_linarith -abstractProof)
 have hneg:∀ x ∈ Set.Ico a r,F x < 0:=by
   rintro x ⟨h₁,h₂⟩
   by_contra! hn
   exact h₂.not_ge (hl (show x ∈ K from ⟨⟨h₁,h₂.le.trans hr.1.2⟩,hn⟩))
 have he:F r=0:=by
   obtain ⟨x,hx,hx'⟩:=intermediate_value_Icc har.le
     (hc.mono (Set.Icc_subset_Icc le_rfl hr.1.2)) (show 0 ∈ Set.Icc (F a) (F r) from ⟨ha.le,h0⟩)
   exact hx.2.eq_or_lt.elim (fun e=>e ▸ hx')
     (fun e=>False.elim ((hneg x ⟨hx.1,e⟩).ne hx'))
 obtain ⟨y,hy,hd⟩:=hs r hr.1 he
 have hlim:=hd.tendsto_slope_zero_left.eventually (gt_mem_nhds hy)
 have hn:∀ᶠ t:ℝ in 𝓝[<] 0,a-r < t:=
   (lt_mem_nhds (show a-r < 0 by grind_linarith -abstractProof)).filter_mono nhdsWithin_le_nhds
 obtain ⟨t,hh,ha',ht⟩:=(hlim.and (hn.and self_mem_nhdsWithin)).exists
 change t < 0 at ht
 have hx:=hneg (r+t) ⟨by grind_linarith -abstractProof,by grind_linarith -abstractProof⟩
 simp only [smul_eq_mul,he,sub_zero] at hh
 exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht.le) hx.le)) hh
variable {n:ℕ}
def flipAt (i:Fin n) (x:Cube n):Cube n:=
 fun j=>if j= i then !(x j) else x j
lemma flip_twice (i:Fin n):Function.Involutive (flipAt i):=by
 intro x
 ext j
 by_cases h:j= i<;>simp [flipAt,h]
lemma avg_flip (i:Fin n) (g:Cube n→ ℝ):
   avg (fun x=>g (flipAt i x))= avg g:=by
 unfold avg
 exact congrArg _ (Equiv.sum_comp (Function.Involutive.toPerm _ (flip_twice i)) g)
def bitD (i:Fin n) (g:Cube n→ ℝ) (x:Cube n):ℝ:=
 bit (x i)*((g x - g (flipAt i x))/2)
def numOp (g:Cube n→ ℝ) (x:Cube n):ℝ:=
 ∑ i,(g x - g (flipAt i x))/2
lemma chi_flip (S:Finset (Fin n)) (i:Fin n) (x:Cube n):
   chi S (flipAt i x)= if i ∈ S then -chi S x else chi S x:=by
 have h:∀ j,bit ((flipAt i x) j)=(if j= i then -1 else 1)*bit (x j):=by
   intro j
   by_cases e:j= i<;>simp [flipAt,e,bit_not]
 unfold chi
 simp_rw [h]
 rw [Finset.prod_mul_distrib,Finset.prod_ite_eq']
 split<;>(clear * -;grobner -abstractProof)
abbrev num_fourier (g:Cube n→ ℝ) (x:Cube n):
   numOp g x= ∑ S:Finset (Fin n),S.card*fhat g S*chi S x:=by
 unfold numOp
 have hw:∀ i,(g x - g (flipAt i x))/2 =
     ∑ S:Finset (Fin n),if i ∈ S then fhat g S*chi S x else 0:=by
   intro i
   conv_lhs=>rw [fourier_expansion g x,fourier_expansion g (flipAt i x)]
   rw [← Finset.sum_sub_distrib,Finset.sum_div]
   exact Finset.sum_congr rfl (fun S _=>by rw [chi_flip]; split<;>(clear * -;grobner -abstractProof))
 simp_rw [hw]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun S _=>?_
 rw [← Finset.sum_filter,(show Finset.univ.filter (fun i=>i ∈ S)= S by ext; simp),Finset.sum_const,nsmul_eq_mul]
 (clear * -;grobner -abstractProof)
lemma hasDeriv_T (g:Cube n→ ℝ) (x:Cube n) {r:ℝ} (hr:0 < r):
   HasDerivAt (fun s=>T s g x) (numOp (T r g) x / r) r:=by
 simp only [num_fourier,fhat_T,T_fourier,Finset.sum_div]
 apply HasDerivAt.fun_sum
 intro S _
 have h:=(((hasDerivAt_id' r).pow S.card).mul_const (fhat g S)).mul_const (chi S x)
 convert h using 1<;>try rfl
 rcases Nat.eq_zero_or_pos S.card with he|he
 · simp [he]
 · rw [show r^S.card= r^(S.card-1)*r by rw [← pow_succ,Nat.sub_add_cancel he]]
   field_simp
lemma avg_sum {ι:Type} (s:Finset ι) (g:ι→ Cube n→ ℝ):
   avg (fun x=>∑ i ∈ s,g i x)= ∑ i ∈ s,avg (g i):=by
 unfold avg
 rw [Finset.sum_comm,Finset.mul_sum]
def rad (r:ℝ) (g:Cube n→ ℝ):Cube n→ ℝ:=
 fun x=>Real.sqrt (1+T r g x)
def energy (U:Cube n→ ℝ):=
 ∑ i,avg (fun x=>(bitD i U x)^2/U x)
lemma edge_sym (i:Fin n) (a b:Cube n→ ℝ)
   (h:∀ x,a x+a (flipAt i x)= b x+b (flipAt i x)):
   avg a= avg b:=by
 have he:=congrArg avg (funext h)
 rw [avg_add,avg_add,avg_flip,avg_flip] at he
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [he]
abbrev edge_deriv (i:Fin n) (g U:Cube n→ ℝ)
   (h:∀ x,0 < U x) (he:∀ x,g x=(U x)^2-1):
   avg (fun x=>(g x - g (flipAt i x))/(4*U x)) =
     -avg (fun x=>(bitD i U x)^2/U x):=by
 rw [← neg_one_mul,← avg_const_mul]
 apply edge_sym i
 intro x
 have h1:=h x
 have h2:=h (flipAt i x)
 simp only [he,bitD,flip_twice i x,mul_pow,bit_sq]
 field_simp
 (clear * -;grobner -abstractProof)
abbrev root_derivative (r:ℝ) (g:Cube n→ ℝ) (hr:0 < r)
   (h:∀ x,0 < 1+T r g x):
   HasDerivAt (fun s=>avg (rad s g)) (-energy (rad r g)/r) r:=by
 let U:=rad r g
 have hu:∀ x,0 < U x:=fun x=>Real.sqrt_pos.mpr (h x)
 have hu':∀ x,T r g x= U x ^ 2 - 1:=fun x=>by
   unfold U rad
   rw [Real.sq_sqrt (h x).le]
   (clear * -;grobner -abstractProof)
 have hd:∀ x,HasDerivAt (fun s=>rad s g x)
     (numOp (T r g) x/r/(2*U x)) r:=
   fun x=>((hasDeriv_T g x hr).const_add 1).sqrt (h x).ne'
 have ha:HasDerivAt (fun s=>avg (rad s g))
     (avg (fun x=>numOp (T r g) x/r/(2*U x))) r:=by
   unfold avg
   apply HasDerivAt.const_mul
   exact HasDerivAt.fun_sum (fun i _=>hd i)
 have hf:(fun x=>numOp (T r g) x/r/(2*U x)) =
     (fun x=>∑ i,r⁻¹ * ((T r g x-T r g (flipAt i x))/(4*U x))):=by
   funext x
   unfold numOp
   simp only [Finset.sum_div]
   refine Finset.sum_congr rfl fun i _=>?_
   ring
 rw [hf,avg_sum] at ha
 simp_rw [avg_const_mul,edge_deriv _ _ _ hu hu'] at ha
 rw [← Finset.mul_sum,Finset.sum_neg_distrib,← div_eq_inv_mul] at ha
 exact ha
def bench (r:ℝ):=(Real.sqrt (1+r)+Real.sqrt (1-r))/2
def gap (g:Cube n→ ℝ) (r:ℝ):=avg (rad r g) - bench r
abbrev ref_derivative {r:ℝ} (hr:0 < r) (hr':r < 1):
   HasDerivAt bench (-(1-bench r^2)*bench r/(r*(2*bench r^2-1))) r:=by
 have hp:0 < 1+r:=by grind_linarith -abstractProof
 have hq:0 < 1-r:=by grind_linarith -abstractProof
 have h₁:=((hasDerivAt_id' r).const_add 1).sqrt hp.ne'
 have h₂:=((hasDerivAt_id' r).const_sub 1).sqrt hq.ne'
 have he:2*bench r^2 - 1= Real.sqrt (1+r)*Real.sqrt (1-r):=by
   unfold bench
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
 rw [he]
 convert (h₁.add h₂).div_const 2 using 1<;>try rfl
 have hsp:=Real.sqrt_pos.mpr hp
 have hsq:=Real.sqrt_pos.mpr hq
 have hR:r=(Real.sqrt (1+r)^2 - Real.sqrt (1-r)^2)/2:=by
   rw [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]; (clear * -;grobner -abstractProof)
 have hD:1-bench r^2=(Real.sqrt (1+r)-Real.sqrt (1-r))^2/4:=by
   unfold bench
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le]
 rw [hD]
 unfold bench
 field_simp
 generalize Real.sqrt (1+r)= p,Real.sqrt (1-r)= q at hR ⊢
 rw [hR]
 (clear * -;grobner -abstractProof)
def sgn (f:Cube n→ Bool):Cube n→ ℝ:=fun x=>bit (f x)
lemma mean_sgn {f:Cube n→ Bool} (hf:Balanced f):avg (sgn f)=0:=by
 have h:sgn f= fun x=>2*(if f x then (1:ℝ) else 0)-1:=by
   ext x
   cases hx:f x<;>norm_num [sgn,hx,bit]
 rw [h,avg_sub,avg_const_mul,avg_const,balanced_avg_indicator hf]
 norm_num
lemma rad_formula (f:Cube n→ Bool) (r:ℝ) (x:Cube n):
   1+T r (sgn f) x=2*noise r f x:=by
 have h:sgn f= fun x=>2*(if f x then (1:ℝ) else 0)-1:=by
   ext y
   cases hy:f y<;>norm_num [sgn,hy,bit]
 rw [h,T_sub,T_const_mul,T_const,noise_eq_T]
 (clear * -;grobner -abstractProof)
abbrev positive_post {f:Cube n→ Bool} (hf:Balanced f)
   {r:ℝ} (hr:0 < r) (hr':r < 1) (x:Cube n):0 < 1+T r (sgn f) x:=by
 have h:∃ y,f y= true:=by
   by_contra! e
   have he:=balanced_avg_indicator hf
   simp only [e,avg_const] at he
   norm_num at he
 obtain ⟨y,hy⟩:=h
 rw [rad_formula,noise_eq_T]
 apply mul_pos (by norm_num)
 refine Finset.sum_pos' (fun z _=>mul_nonneg ?_ (kernel_nonneg (by grind_linarith -abstractProof) hr'.le x z))
   ⟨y,Finset.mem_univ _,?_⟩
 · dsimp only; split<;>norm_num
 · simp only [hy,if_true,one_mul]
   exact Finset.prod_pos (fun i _=>by split<;>grind_linarith -abstractProof)
lemma gap_eq {f:Cube n→ Bool} (hf:Balanced f) (r:ℝ) (k:Fin n) (s:Bool):
   Real.sqrt 2*(stab r (fun x=>x k == s) - stab r f)=2*gap (sgn f) r:=by
 have h:rad r (sgn f)= fun x=>Real.sqrt 2*Real.sqrt (noise r f x):=by
   ext x
   unfold rad
   rw [rad_formula,Real.sqrt_mul (by norm_num:(0:ℝ)≤2)]
 have he (a:ℝ):Real.sqrt 2*Real.sqrt (a/2)= Real.sqrt a:=by
   rw [← Real.sqrt_mul (by norm_num:(0:ℝ)≤2),mul_div_cancel₀ _ (by norm_num)]
 rw [stab_dictator,stab_eq_one_sub_two_avg_sqrt _ hf,gap,h,avg_const_mul]
 unfold bench
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [he (1+r),he (1-r)]
abbrev gap_linear {g:Cube n→ ℝ} (hg:∀ x,(g x)^2=1) (h0:avg g=0)
   (hh:¬ ∃ S:Finset (Fin n),2≤ S.card∧fhat g S ≠ 0) (r:ℝ):gap g r=0:=by
 have hT (x:Cube n):T r g x= r*g x:=by
   rw [T_fourier]
   conv_rhs=>rw [fourier_expansion g x,Finset.mul_sum]
   apply Finset.sum_congr rfl
   intro S _
   rcases (show S.card=0∨S.card=1∨2≤ S.card by omega) with h|h|h
   · have he:S= ∅:=Finset.card_eq_zero.mp h
     subst S
     simp [fhat,chi_empty,h0]
   · rw [h,pow_one]; (clear * -;grobner -abstractProof)
   · have hz:fhat g S=0:=by_contra fun hn=>hh ⟨S,h,hn⟩
     rw [hz]; (clear * -;grobner -abstractProof)
 let c:=(Real.sqrt (1+r)-Real.sqrt (1-r))/2
 have hR:rad r g= fun x=>bench r+c*g x:=by
   ext x
   unfold rad bench c
   rw [hT]
   rcases sq_eq_one_iff.mp (hg x) with e|e<;>rw [e]<;>ring_nf
 rw [gap,hR,avg_add,avg_const,avg_const_mul,h0]
 (clear * -;grobner -abstractProof)
lemma ref_pos {r:ℝ} (hr:0 < r) (hr':r < 1):
   0 < 2*bench r^2-1:=by
 have hp:0 < 1+r:=by grind_linarith -abstractProof
 have hq:0 < 1-r:=by grind_linarith -abstractProof
 unfold bench
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [Real.sq_sqrt hp.le,Real.sq_sqrt hq.le,
   mul_pos (Real.sqrt_pos.mpr hp) (Real.sqrt_pos.mpr hq)]
abbrev continuation {f:Cube n→ Bool} (hf:Balanced f)
   {b:ℝ} (hb:b < 1) (hbase:0≤ gap (sgn f) b)
   (hE:∀ r:ℝ,0 < r→ r≤ b→ gap (sgn f) r=0 →
     (∃ S:Finset (Fin n),2≤ S.card∧fhat (sgn f) S ≠ 0) →
     (1-bench r^2)*bench r < (2*bench r^2-1)*energy (rad r (sgn f)))
   (a:ℝ) (ha:0 < a) (hab:a≤ b):0≤ gap (sgn f) a:=by
 by_cases hg:∃ S:Finset (Fin n),2≤ S.card∧fhat (sgn f) S ≠ 0
 · have hd (r:ℝ) (hr:r ∈ Set.Icc a b):=
     (root_derivative r (sgn f) (ha.trans_le hr.1)
       (positive_post hf (ha.trans_le hr.1) (hr.2.trans_lt hb))).sub
         (ref_derivative (ha.trans_le hr.1) (hr.2.trans_lt hb))
   refine continue_left hab (fun r hr=>(hd r hr).continuousAt.continuousWithinAt) hbase ?_
   intro r hr he
   refine ⟨_,?_,hd r hr⟩
   have hp:=ha.trans_le hr.1
   have hq:=ref_pos hp (hr.2.trans_lt hb)
   have hi:=hE r hp hr.2 he hg
   rw [sub_neg,div_lt_div_iff₀ hp (mul_pos hp hq)]
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_lt_mul_of_pos_left hi hp]
 · exact (gap_linear (fun x=>bit_sq (f x)) (mean_sgn hf) hg a).ge
def wt (z:ℝ) (i:ℕ):=(z⁻¹)^(i-1) - 1
abbrev relaxed_parseval {g:Cube n→ ℝ} (h0:avg g=0) (hg:∀ x,g x ^ 2=1)
   (hh:∃ S:Finset (Fin n),2≤ S.card∧fhat g S ≠ 0)
   {r z:ℝ} (hr:0 < r) (hz:r^2 < z):
   (∑ S:Finset (Fin n),(1+wt z S.card)*fhat (T r g) S ^ 2) < r^2:=by
 have hz':0 < z:=lt_trans (by positivity) hz
 have he:∀ S:Finset (Fin n),1≤ S.card →
     (1+wt z S.card)*fhat (T r g) S ^ 2 =
     (r^2/z)^(S.card-1)*(r^2*fhat g S ^ 2):=by
   intro S hs
   rw [fhat_T,mul_pow,← pow_mul,Nat.mul_comm,pow_mul]
   unfold wt
   rw [show 1+((z⁻¹)^(S.card-1)-1)=(z⁻¹)^(S.card-1) by (clear * -;grobner -abstractProof),div_eq_mul_inv,mul_pow]
   conv_lhs=>rw [show (r^2)^S.card=(r^2)^(S.card-1)*r^2 by
     rw [← pow_succ,Nat.sub_add_cancel hs]]
   (clear * -;grobner -abstractProof)
 have hp:(∑ S:Finset (Fin n),fhat g S^2)=1:=by
   rw [← parseval]
   simp_rw [hg,avg_const]
 calc
   _ < ∑ S:Finset (Fin n),r^2*fhat g S ^ 2:=by
     apply Finset.sum_lt_sum
     · intro S _
       by_cases hs:S= ∅
       · subst S
         rw [fhat_T]; simp [fhat,chi_empty,h0]
       · rw [he S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs))]
         exact mul_le_of_le_one_left (by positivity)
           (pow_le_one₀ (by positivity) ((div_le_one hz').mpr hz.le))
     · obtain ⟨S,hs,hs'⟩:=hh
       refine ⟨S,Finset.mem_univ _,?_⟩
       rw [he S (by omega)]
       exact mul_lt_of_lt_one_left (by positivity)
         (pow_lt_one₀ (by positivity) ((div_lt_one hz').mpr hz) (by omega))
   _= _:=by rw [← Finset.mul_sum,hp,mul_one]
lemma fhat_affine (L:ℝ) (ψ V:Cube n→ ℝ) (S:Finset (Fin n)):
   fhat (fun x=>L*(2*ψ x+V x)) S= L*(2*fhat ψ S+fhat V S):=by
 unfold fhat
 simp only [mul_assoc,add_mul,avg_const_mul,avg_add]
abbrev moment_neg {g:Cube n→ ℝ} (h0:avg g=0) (hg:∀ x,g x ^ 2=1)
   (hh:∃ S:Finset (Fin n),2≤ S.card∧fhat g S ≠ 0)
   {r z L D:ℝ} (hr:0 < r) (hz:r^2 < z) (hL:0 < L) (hD:r^2=4*L^4*D)
   (ψ V:Cube n→ ℝ) (hm:avg (fun x=>ψ x^2)= D)
   (h:∀ x,T r g x= L^2*(2*ψ x+V x)):
   4*avg (fun x=>ψ x*V x)+avg (fun x=>V x^2) +
     (∑ S:Finset (Fin n),wt z S.card*(2*fhat ψ S+fhat V S)^2) < 0:=by
 have ha:=relaxed_parseval h0 hg hh hr hz
 rw [funext h,hD] at ha
 simp_rw [fhat_affine] at ha
 have he:(∑ S:Finset (Fin n),(1+wt z S.card)*(L^2*(2*fhat ψ S+fhat V S))^2) =
     L^4*(4*avg (fun x=>ψ x^2)+4*avg (fun x=>ψ x*V x)+avg (fun x=>V x^2)+
       ∑ S:Finset (Fin n),wt z S.card*(2*fhat ψ S+fhat V S)^2):=by
   rw [parseval,avg_mul_eq_sum_fhat,parseval]
   simp only [Finset.mul_sum,← Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun i _=>by (clear * -;grobner -abstractProof)
 rw [he,hm] at ha
 apply lt_of_mul_lt_mul_left _ (show 0≤ L^4 by positivity)
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [ha]
abbrev energy_scale {L:ℝ} (hL:0 < L) (U ψ:Cube n→ ℝ)
   (he:∀ x,U x= L*(1+ψ x)):
   energy U= L*(∑ i,avg (fun x=>(bitD i ψ x)^2/(1+ψ x))):=by
 unfold energy
 rw [Finset.mul_sum]
 refine Finset.sum_congr rfl fun i _=>?_
 rw [← avg_const_mul]
 apply congrArg avg
 funext x
 unfold bitD
 rw [he,he]
 have hf:L*(1+ψ x) - L*(1+ψ (flipAt i x))= L*(ψ x-ψ (flipAt i x)):=by (clear * -;grobner -abstractProof)
 rw [hf,div_eq_mul_inv (_^2),mul_inv,div_eq_mul_inv (_^2)]
 field_simp
abbrev zero_stats {g:Cube n→ ℝ} (h0:avg g=0)
   {r L D:ℝ} (hL:0 < L) (hD:L^2*(1+D)=1)
   (hu:∀ x,0 < 1+T r g x) (hzero:avg (rad r g)= L) (ψ:Cube n→ ℝ)
   (he:∀ x,rad r g x= L*(1+ψ x)):
   avg ψ=0∧avg (fun x=>ψ x ^ 2)= D∧
   (∀ x,T r g x= L^2*(2*ψ x+(ψ x^2-D))):=by
 have hU (x):(L*(1+ψ x))^2=1+T r g x:=by
   rw [← he]
   exact Real.sq_sqrt (hu x).le
 have ha (x):T r g x= L^2*(2*ψ x+(ψ x^2-D)):=by
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hU x,hD]
 have hm:avg ψ=0:=by
   rw [funext he,avg_const_mul,avg_add,avg_const] at hzero
   have:L*(avg ψ)=0:=by grind_linarith -abstractProof
   exact (mul_eq_zero.mp this).resolve_left hL.ne'
 refine ⟨hm,?_,ha⟩
 have hv:=avg_T r g
 rw [funext ha,h0,avg_const_mul,avg_add,avg_const_mul,avg_sub,avg_const,hm] at hv
 have:=(mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ hL.ne')
 grind_linarith -abstractProof
lemma avg_bit_deriv (i:Fin n) (g:Cube n→ ℝ):
   avg (bitD i g)= fhat g {i}:=by
 unfold fhat
 apply edge_sym i
 intro x
 simp only [bitD,flip_twice i x,chi_singleton]
 have hb:bit (flipAt i x i)= - bit (x i):=by simp [flipAt,bit_not]
 rw [hb]
 (clear * -;grobner -abstractProof)
lemma avg_sq_deriv (i:Fin n) (g p:Cube n→ ℝ)
   (hp:∀ x,p (flipAt i x)= p x):
   avg (fun x=>g x*bitD i g x*p x) =
     (1/2)*avg (fun x=>bitD i (fun y=>g y ^ 2) x*p x):=by
 rw [← avg_const_mul]
 apply edge_sym i
 intro x
 simp only [bitD,flip_twice i x,hp]
 have hb:bit (flipAt i x i)= - bit (x i):=by simp [flipAt,bit_not]
 rw [hb]
 (clear * -;grobner -abstractProof)
lemma bitD_flip (i:Fin n) (g:Cube n→ ℝ) (x:Cube n):
   bitD i g (flipAt i x)= bitD i g x:=by
 have hb:bit (flipAt i x i)= - bit (x i):=by simp [flipAt,bit_not]
 unfold bitD
 rw [hb,flip_twice i x]
 (clear * -;grobner -abstractProof)
lemma avg_V_deriv (i:Fin n) (g:Cube n→ ℝ) (D:ℝ):
   avg (fun x=>g x*bitD i g x)=(1/2)*fhat (fun x=>g x ^ 2 - D) {i}:=by
 have h:=avg_sq_deriv i g (fun _=>1) (fun _=>rfl)
 simp only [mul_one] at h
 have he:bitD i (fun x=>g x^2-D)= bitD i (fun x=>g x^2):=by
   funext x; unfold bitD; (clear * -;grobner -abstractProof)
 rw [← avg_bit_deriv,he]
 exact h
abbrev dirichlet (g p:Cube n→ ℝ):
   (∑ i,avg (fun x=>bitD i g x*bitD i p x)) =
     ∑ S:Finset (Fin n),(S.card:ℝ)*fhat g S*fhat p S:=by
 have hi (i:Fin n):avg (fun x=>bitD i g x*bitD i p x) =
     avg (fun x=>((g x - g (flipAt i x))/2)*p x):=by
   apply edge_sym i
   intro x
   simp only [bitD_flip,flip_twice i x]
   unfold bitD
   simp only [mul_mul_mul_comm (bit (x i)) _ (bit (x i)),bit_mul_bit_self]
   (clear * -;grobner -abstractProof)
 simp_rw [hi]
 rw [← avg_sum]
 simp_rw [← Finset.sum_mul]
 change avg (fun x=>numOp g x*p x)= _
 rw [avg_mul_eq_sum_fhat]
 have h:numOp g= fun x=>∑ S:Finset (Fin n),S.card*fhat g S*chi S x:=
   funext (num_fourier g)
 rw [h]
 apply Finset.sum_congr rfl
 intro S _
 rw [fhat_linear_comb]
abbrev fhat_d (f:Cube n→ ℝ) (i:Fin n) (S:Finset (Fin n)):
   fhat (bitD i f) S= if i ∈ S then 0 else fhat f (insert i S):=by
 unfold fhat
 by_cases hi:i ∈ S
 · rw [if_pos hi]
   have e:=avg_flip i (fun x=>bitD i f x*chi S x)
   simp only [bitD_flip,chi_flip,if_pos hi,mul_neg] at e
   simp only [avg,Finset.sum_neg_distrib,mul_neg] at e ⊢
   linarith only [e]
 · rw [if_neg hi]
   apply edge_sym i
   intro x
   have hc:chi (insert i S) x= bit (x i)*chi S x:=Finset.prod_insert hi
   simp only [bitD_flip,chi_flip,if_neg hi,Finset.mem_insert_self,if_true,hc]
   unfold bitD
   (clear * -;grobner -abstractProof)
lemma bit_product (i:Fin n) (f g:Cube n→ ℝ):
   avg (fun x=>bit (x i)*f x*g x) =
     avg (fun x=>f x*bitD i g x)+avg (fun x=>g x*bitD i f x):=by
 rw [← avg_add]
 apply edge_sym i
 intro x
 have hb:bit (flipAt i x i)= -bit (x i):=by simp [flipAt,bit_not]
 simp only [bitD_flip,hb]
 unfold bitD
 (clear * -;grobner -abstractProof)
def linear (a:Fin n→ ℝ) (x:Cube n):=∑ i,a i*bit (x i)
def up (a:Fin n→ ℝ) (f g:Cube n→ ℝ):=
 ∑ i,a i*avg (fun x=>f x*bitD i g x)
lemma linear_prod (a:Fin n→ ℝ) (f g:Cube n→ ℝ):
   avg (fun x=>linear a x*f x*g x)= up a f g+up a g f:=by
 have h:(fun x=>linear a x*f x*g x) =
     (fun x=>∑ i,a i*(bit (x i)*f x*g x)):=by
   funext x
   simp only [linear,Finset.sum_mul,mul_assoc]
 rw [h,avg_sum]
 simp_rw [avg_const_mul,bit_product,mul_add]
 rw [Finset.sum_add_distrib]
 rfl
lemma up_fourier (a:Fin n→ ℝ) (f g:Cube n→ ℝ):
   up a f g= ∑ S:Finset (Fin n),∑ i,if i ∈ S then 0 else
     a i*fhat f S*fhat g (insert i S):=by
 unfold up
 simp_rw [avg_mul_eq_sum_fhat,Finset.mul_sum]
 rw [Finset.sum_comm]
 refine Finset.sum_congr rfl fun S _=>Finset.sum_congr rfl fun i _=>?_
 rw [fhat_d]
 split<;>(clear * -;grobner -abstractProof)
abbrev linear_cross (a:Fin n→ ℝ) (f:Cube n→ ℝ):
   avg (fun x=>linear a x*f x)= ∑ i,a i*fhat f {i}:=by
 have h:(fun x=>linear a x*f x) =
     (fun x=>∑ i,a i*(f x*chi {i} x)):=by
   funext x
   simp only [linear,Finset.sum_mul,chi_singleton]
   apply Finset.sum_congr rfl
   intro i _
   (clear * -;grobner -abstractProof)
 rw [h,avg_sum]
 simp_rw [avg_const_mul]
 rfl
lemma linear_hat_one (a:Fin n→ ℝ) (i:Fin n):
   fhat (linear a) {i}= a i:=by
 rw [fhat,linear_cross]
 simp only [fhat,avg_chi_mul]
 simp
lemma linear_hat_zero (a:Fin n→ ℝ) {S:Finset (Fin n)} (hs:S.card ≠ 1):
   fhat (linear a) S=0:=by
 rw [fhat,linear_cross]
 apply Finset.sum_eq_zero
 intro i _
 have h:S ≠ {i}:=fun e=>hs (by simp [e])
 simp [fhat,avg_chi_mul,h]
lemma linear_norm (a:Fin n→ ℝ):
   avg (fun x=>linear a x ^ 2)= ∑ i,a i ^ 2:=by
 simp only [sq,linear_cross,linear_hat_one]
lemma linear_deriv (a:Fin n→ ℝ) (i:Fin n) (x:Cube n):
   bitD i (linear a) x= a i:=by
 unfold bitD linear
 rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
 · simp [flipAt,bit_not]
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) a i*bit_sq (x i)
 · intro j _ hj
   simp [flipAt,hj]
 · simp
def synth (c:Finset (Fin n)→ ℝ) (x:Cube n):=
 ∑ S,c S*chi S x
lemma synth_hat (c:Finset (Fin n)→ ℝ) (S:Finset (Fin n)):
   fhat (synth c) S= c S:=fhat_linear_comb c S
lemma avg_center (f:Cube n→ ℝ):
   avg f= fhat f ∅:=by simp [fhat,chi_empty]
lemma fhat_sub (f g:Cube n→ ℝ) (S:Finset (Fin n)):
   fhat (fun x=>f x - g x) S= fhat f S - fhat g S:=by
 simp only [fhat,sub_mul,avg_sub]
def dir (f g:Cube n→ ℝ):=
 ∑ i,avg (fun x=>bitD i f x*bitD i g x)
lemma up_add (a:Fin n→ ℝ) (b c f:Cube n→ ℝ):
   up a (fun x=>b x+c x) f= up a b f+up a c f:=by
 simp only [up,add_mul,avg_add,mul_add,Finset.sum_add_distrib]
lemma up_linear_zero (a:Fin n→ ℝ) {ψ:Cube n→ ℝ} (hψ:avg ψ=0):
   up a ψ (linear a)=0:=by
 have h (i:Fin n):avg (fun x=>ψ x*a i)=0:=by
   simp_rw [mul_comm _ (a i),avg_const_mul,hψ,mul_zero]
 simp only [up,linear_deriv,h,mul_zero,Finset.sum_const_zero]
namespace Light
def gamma (d w:ℝ):=(71+25*d+128*w)/512
def form (d w i c a j p q:ℝ):=
 (55/64*(1-d)*i-3/2*a-(3/20+7/10*w+5/8*(d-w))*j)*p^2+((7+25*d)/128*a-25/128*(1-d)*i)*p*q-(5/14+5/3*w)*a*(1/4*p+5/8*q)^2+
 gamma d w*(a*q^2+c*(2*p+q)^2)

lemma quad {a b c:ℝ} (ha:0<a) (hc:b^2≤4*a*c) (x y:ℝ):
   0≤ a*x^2+b*x*y+c*y^2:=by
 apply nonneg_of_mul_nonneg_left _ (show 0 < 4*a by positivity)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) sq_nonneg (2*a*x+b*y)+y^2*hc

def gram (x y i k a j:ℤ):ℤ × ℤ × ℤ:=
 let h:=15000+70*y
 let g:=35*(71000+25*x+128*y)
 (204120*55*(1000-x)*i-6531840000*3*a-326592*(6000+28*y+25*(x-y))*j-19440*h*a+4*k*g,
  102060*((7000+25*x)*a-25*(1000-x)*i)-19440*5*h*a+4*k*g,
  (729*a+k)*g-4860*25*h*a)
def gramOK (x y i k a j:ℤ):Bool:=
 let z:=gram x y i k a j
 decide (0 < z.1∧z.2.1^2≤4*z.1*z.2.2)
abbrev gram_form (x y i k a j:ℤ) (p q:ℝ) (h:gramOK x y i k a j):
   0≤ form (x/1000) (y/1000) i (k/729) a j p q:=by
 let z:=gram x y i k a j
 have h:0 < z.1∧z.2.1^2≤4*z.1*z.2.2:=of_decide_eq_true h
 have ha:0 < (z.1:ℝ):=by exact_mod_cast (show 0 < z.1 from h.1)
 have hc:(z.2.1:ℝ)^2≤4*(z.1:ℝ)*z.2.2:=by
   exact_mod_cast (show z.2.1^2≤4*z.1*z.2.2 from h.2)
 apply nonneg_of_mul_nonneg_right _ (by norm_num: (0:ℝ) < 13063680000)
 convert quad ha hc p q using 1<;>try rfl
 simp only [z,gram,form,gamma]
 push_cast
 (clear * -;grobner -abstractProof)
set_option maxHeartbeats 3500000 in
abbrev corners {d w:ℝ} (hd:d≤273/1000) (hw:0≤ w) (hw':w≤ d)
   (i c a j p q:ℝ) (hs:(i=2∧c=13/27∧a=1∧j=0) ∨
     (i=3∧c=871/729∧a=1∧j=3)∨(i=1∧c=520/729∧a=0∧j=1)):
   0≤ form d w i c a j p q:=by
 have ht (x y:ℝ) (h:(x=0∧y=0)∨(x=273/1000∧y=0)∨(x=273/1000∧y=273/1000)):
     0≤ form x y i c a j p q:=by
   rcases hs with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
     rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · convert gram_form 0 0 2 351 1 0 p q (by decide +kernel) using 2<;>norm_num
   · convert gram_form 273 0 2 351 1 0 p q (by decide +kernel) using 2<;>norm_num
   · convert gram_form 273 273 2 351 1 0 p q (by decide +kernel) using 2<;>norm_num
   · convert gram_form 0 0 3 871 1 3 p q (by decide +kernel) using 2<;>norm_num
   · convert gram_form 273 0 3 871 1 3 p q (by decide +kernel) using 2<;>norm_num
   · convert gram_form 273 273 3 871 1 3 p q (by decide +kernel) using 2<;>norm_num
   · convert gram_form 0 0 1 520 0 1 p q (by decide +kernel) using 2<;>norm_num
   · convert gram_form 273 0 1 520 0 1 p q (by decide +kernel) using 2<;>norm_num
   · convert gram_form 273 273 1 520 0 1 p q (by decide +kernel) using 2<;>norm_num
 have h0:=ht _ _ (.inl ⟨rfl,rfl⟩)
 have h1:=ht _ _ (.inr (.inl ⟨rfl,rfl⟩))
 have h2:=ht _ _ (.inr (.inr ⟨rfl,rfl⟩))
 unfold form gamma at *
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 1000/273*mul_nonneg (sub_nonneg.mpr hd) h0 +
   1000/273*mul_nonneg (sub_nonneg.mpr hw') h1+1000/273*mul_nonneg hw h2

lemma wgt (m:ℕ):13/27+520/729*m≤ wt (27/40) (m+2):=by
 unfold wt
 rw [Nat.add_sub_assoc (by decide:1≤2)]
 induction m with
 | zero=>norm_num
 | succ m ih=>
   rw [Nat.succ_add,pow_succ]
   push_cast
   norm_num at *
   linarith («discharger»:=by clear * -;grobner -abstractProof) [show (0:ℝ)≤ m by positivity]

abbrev mode {d w:ℝ} (hd:d≤273/1000) (hw:0≤ w) (hw':w≤ d)
   (i:ℕ) (hi:2≤ i) (p q:ℝ):
   0≤ form d w i (wt (27/40) i) 1 (if 3≤ i then (i:ℝ) else 0) p q:=by
 obtain ⟨m,rfl⟩:∃ m:ℕ,i=m+2:=⟨i-2,by omega⟩
 have g:0≤ gamma d w:=by unfold gamma;grind_linarith -abstractProof
 have h:=mul_nonneg (mul_nonneg g (sub_nonneg.mpr (wgt m))) (sq_nonneg (2*p+q))
 cases m with
 | zero=>
   have h0:=corners hd hw hw' _ _ _ _ p q (.inl ⟨rfl,rfl,rfl,rfl⟩)
   rw [if_neg (by omega)]
   unfold form at *
   push_cast at *
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h0+h
 | succ m=>
   have h0:=corners hd hw hw' _ _ _ _ p q (.inr (.inl ⟨rfl,rfl,rfl,rfl⟩))
   have h1:=corners hd hw hw' _ _ _ _ p q (.inr (.inr ⟨rfl,rfl,rfl,rfl⟩))
   rw [if_pos (by omega)]
   unfold form at *
   push_cast at *
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h0+(m:ℝ)*h1+h
end Light
namespace Light
lemma energyPoint {d u:ℝ} (hd:0 < 1-d) (hu:0 < 1+u) (a v:ℝ):
   (1-d)*(55/64*(v*v)-25/64*(u*v*v))+5/4*(a*((u^2-d)*v))+2*(3/8*(3/8+5/8*d)+5/8*d)*(a*v) - 2*(39/64+25/64*d)*a*(u*v) -
     (a^2/(1-d))*((1+u)*((3/8+5/8*d)-u)^2)≤(1-d)*(v^2/(1+u)):=by
 apply le_of_mul_le_mul_left _ (mul_pos hd hu)
 rw [show (1-d)*(1+u)*((1-d)*(v^2/(1+u)))=(1-d)^2*v^2 by field_simp]
 rw [mul_sub,show (1-d)*(1+u)*(a^2/(1-d)*((1+u)*((3/8+5/8*d)-u)^2))=
   a^2*(1+u)^2*((3/8+5/8*d)-u)^2 by field_simp]
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) sq_nonneg ((1-d)*(5/8*u-3/8)*v+a*(1+u)*((3/8+5/8*d)-u))

abbrev energySum {d:ℝ} (hd:0 < 1-d) (ψ V:Cube n→ ℝ) (a:Fin n→ ℝ)
   (hψ:avg ψ=0) (h2:avg (fun x=>ψ x^2)=d)
   (hV:∀ x,V x=ψ x^2-d) (ha:∀ i,fhat ψ {i}=a i)
   (hu:∀ x,0 < 1+ψ x):
   let w:=∑ i,a i^2
   (1-d)*(55/64*dir ψ ψ-25/128*dir V ψ)+5/4*up a V ψ+(9/64+55/64*d)*w-
     (39/64+25/64*d)*avg (fun x=>linear a x*V x)-w/(1-d)*avg (fun x=>ψ x*V x) ≤
     (1-d)*∑ i,avg (fun x=>(bitD i ψ x)^2/(1+ψ x)):=by
 intro w
 have he:avg (fun x=>(1+ψ x)*((3/8+5/8*d)-ψ x)^2)=(9/64+55/64*d)*(1-d)+avg (fun x=>ψ x*V x):=by
   rw [show (fun x=>(1+ψ x)*((3/8+5/8*d)-ψ x)^2)=
     fun x=>(3/8+5/8*d)^2+((3/8+5/8*d)^2-2*(3/8+5/8*d)+d)*ψ x+(1-2*(3/8+5/8*d))*ψ x^2+ψ x*V x by funext x;rw [hV];(clear * -;grobner -abstractProof)]
   simp only [avg_add,avg_const_mul,avg_const,hψ,h2]
   (clear * -;grobner -abstractProof)
 have step (i:Fin n):
     (1-d)*(55/64*avg (fun x=>bitD i ψ x*bitD i ψ x)-
       25/128*avg (fun x=>bitD i V x*bitD i ψ x))+
     5/4*(a i*avg (fun x=>V x*bitD i ψ x))+2*(3/8*(3/8+5/8*d)+5/8*d)*(a i^2)-(39/64+25/64*d)*(a i*fhat V {i})-
     ((9/64+55/64*d)+1/(1-d)*avg (fun x=>ψ x*V x))*(a i^2) ≤
     (1-d)*avg (fun x=>(bitD i ψ x)^2/(1+ψ x)):=by
   have hj:avg (fun x=>ψ x*bitD i ψ x*bitD i ψ x)=
       1/2*avg (fun x=>bitD i V x*bitD i ψ x):=by
     have hv:bitD i V=bitD i (fun x=>ψ x^2):=by
       funext x; simp only [bitD,hV];(clear * -;grobner -abstractProof)
     rw [hv,avg_sq_deriv i ψ _ (bitD_flip i ψ)]
   have hx:(1-d)*(55/64*avg (fun x=>bitD i ψ x*bitD i ψ x)-
       25/64*avg (fun x=>ψ x*bitD i ψ x*bitD i ψ x))+
       5/4*(a i*avg (fun x=>V x*bitD i ψ x))+2*(3/8*(3/8+5/8*d)+5/8*d)*(a i*avg (bitD i ψ))-
       2*(39/64+25/64*d)*a i*avg (fun x=>ψ x*bitD i ψ x)-
       (a i^2/(1-d))*avg (fun x=>(1+ψ x)*((3/8+5/8*d)-ψ x)^2) ≤
       (1-d)*avg (fun x=>(bitD i ψ x)^2/(1+ψ x)):=by
     simp only [← avg_const_mul,← avg_sub,← avg_add]
     apply avg_mono
     intro x
     rw [hV];exact energyPoint hd (hu x) _ _
   have hf:avg (fun x=>ψ x*bitD i ψ x)=1/2*fhat V {i}:=by
     rw [funext hV,avg_V_deriv i ψ d]
   rw [hj,hf,he,avg_bit_deriv,ha,
     show (a i^2/(1-d))*((9/64+55/64*d)*(1-d)+avg (fun x=>ψ x*V x)) =
       ((9/64+55/64*d)+1/(1-d)*avg (fun x=>ψ x*V x))*(a i^2) by field_simp] at hx
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hx]
 have h:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>step i)
 simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
 rw [linear_cross]
 unfold dir up w
 simp only [div_eq_mul_inv] at h ⊢
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [h]
end Light
namespace Light
def cut (ψ:Cube n→ ℝ):=synth (fun S=>if 3≤ S.card then fhat ψ S else 0)
def tail (i:ℕ):ℝ:=if 3≤ i then i else 0
def rest (ψ:Cube n→ ℝ) (a:Fin n→ ℝ):=fun x=>ψ x-linear a x
lemma remMean {f:Cube n→ ℝ} (hf:avg f=0) (a:Fin n→ ℝ):
   avg (rest f a)=0:=by
 unfold rest;rw [avg_sub,hf,avg_center (linear a),linear_hat_zero _ (by simp),sub_zero]
abbrev cut_up {f:Cube n→ ℝ} (hf:avg f=0) (a b:Fin n→ ℝ)
   (ha:∀ i,fhat f {i}=a i) (ψ:Cube n→ ℝ):
   up b (rest f a) ψ=up b (rest f a) (cut ψ):=by
 rw [up_fourier,up_fourier]
 refine Finset.sum_congr rfl fun S _=>Finset.sum_congr rfl fun i _=>?_
 by_cases hi:i ∈ S
 · simp [hi]
 rw [if_neg hi,if_neg hi,cut,synth_hat,Finset.card_insert_of_notMem hi]
 split
 · rfl
 next h =>
   have hz:fhat (rest f a) S=0:=by
     rcases show S.card=0∨S.card=1 by omega with e|e
     · rw [Finset.card_eq_zero.mp e,← avg_center,remMean hf]
     obtain ⟨j,hj⟩:=Finset.card_eq_one.mp e
     unfold rest;rw [hj,fhat_sub,ha,linear_hat_one,sub_self]
   simp [hz]
lemma cut_dir (ψ:Cube n→ ℝ):
   dir (cut ψ) (cut ψ)= ∑ S:Finset (Fin n),tail S.card*fhat ψ S^2:=by
 rw [dir,dirichlet]
 refine Finset.sum_congr rfl fun S _=>?_
 rw [cut,synth_hat,tail]
 split<;>(clear * -;grobner -abstractProof)
lemma square_norm (f:Cube n→ ℝ) (a:Fin n→ ℝ) (ha:∀ i,fhat f {i}=a i):
   avg (fun x=>rest f a x ^ 2)=avg (fun x=>f x^2)-∑ i,a i^2:=by
 rw [show (fun x=>rest f a x ^ 2)=(fun x=>f x^2-2*(linear a x*f x)+linear a x^2) by
   funext x;unfold rest;(clear * -;grobner -abstractProof),avg_add,avg_sub,avg_const_mul,linear_norm,linear_cross]
 simp_rw [ha,← sq]
 (clear * -;grobner -abstractProof)

abbrev identity {ψ V:Cube n→ ℝ} {d:ℝ} (hψ:avg ψ=0) (hV:∀ x,V x=ψ x^2-d)
   (hv:avg V=0) (a b:Fin n→ ℝ)
   (ha:∀ i,fhat ψ {i}=a i) (hb:∀ i,fhat V {i}=b i):
   2*up a V ψ=2*up a (rest V b) (cut ψ)+(∑ i,b i^2)-
     2*up b (rest ψ a) (cut ψ):=by
 have h0 (c e:Fin n→ ℝ):up c ψ (linear e)=0:=by
   have hh (i:Fin n):avg (fun x=>ψ x*e i)=0:=by
     simp_rw [mul_comm _ (e i),avg_const_mul,hψ,mul_zero]
   simp only [up,linear_deriv,hh,mul_zero,Finset.sum_const_zero]
 have hs:up a (linear b) ψ=up b (linear a) ψ:=by
   have he:(fun x=>linear a x*linear b x*ψ x)=(fun x=>linear b x*linear a x*ψ x):=by
     funext x;(clear * -;grobner -abstractProof)
   have h:=congrArg avg he
   rw [linear_prod,linear_prod,h0,h0] at h;exact add_right_cancel h
 have ht:2*up b ψ ψ=∑ i,b i^2:=by
   have hu (i):avg (fun x=>ψ x*bitD i ψ x)=1/2*b i:=by
     rw [← hb,funext hV,avg_V_deriv i ψ d]
   rw [up,Finset.mul_sum];exact Finset.sum_congr rfl fun i _=>by rw [hu];(clear * -;grobner -abstractProof)
 have hw (f g:Cube n→ ℝ) (c e:Fin n→ ℝ):
     up c (rest f e) g+up c (linear e) g=up c f g:=by
   rw [← up_add];simp [rest]
 rw [← cut_up hv b a hb,← cut_up hψ a b ha]
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [hw V ψ a b,hw ψ ψ b a,hs,ht]
end Light
namespace Light
abbrev cubeIneq {d:ℝ} (ψ V:Cube n→ ℝ) (a:Fin n→ ℝ) (hψ:avg ψ=0)
   (hV:∀ x,V x=ψ x^2-d) (hu:∀ x,0 < 1+ψ x):
   up a (rest ψ a) (rest ψ a)-avg (fun x=>rest ψ a x^2) ≤
     avg (fun x=>ψ x*V x)-3/2*avg (fun x=>linear a x*V x):=by
 have ha:avg (linear a)=0:=by rw [avg_center,linear_hat_zero a (by simp)]
 have h3:avg (fun x=>linear a x*linear a x*linear a x)=0:=by
   rw [linear_prod,up_linear_zero a ha,zero_add]
 have he:(fun x=>ψ x*V x-3/2*(linear a x*V x))=
     fun x=>ψ x*rest ψ a x^2+1/2*(linear a x*rest ψ a x*rest ψ a x)-
     1/2*(linear a x*linear a x*linear a x)-d*ψ x+(3/2*d)*linear a x:=by
   funext x;rw [hV];unfold rest;(clear * -;grobner -abstractProof)
 have h:=congrArg avg he
 simp only [avg_sub,avg_add,avg_const_mul,h3,ha,hψ] at h
 rw [linear_prod] at h
 have hp:=avg_nonneg (g:=fun x=>ψ x*rest ψ a x^2+rest ψ a x^2) (fun x=>by
   rw [← add_one_mul];exact mul_nonneg (by linarith («discharger»:=by clear * -;grobner -abstractProof) only [hu x]) (sq_nonneg _))
 rw [avg_add] at hp
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [hp,h]

abbrev youngAll (a:Fin n→ ℝ) (f g:Cube n→ ℝ):
   let w:=∑ i,a i^2
   0≤2*up a f g+(5/14+5/3*w)*avg (fun x=>f x^2)+(3/20+7/10*w)*dir g g:=by
 intro w
 let q:=fun x=>∑ i,a i*bitD i g x
 have h (x:Cube n):
     0≤2*(∑ i,a i*(f x*bitD i g x))+(5/14+5/3*w)*f x^2+
       (3/20+7/10*w)*(∑ i,bitD i g x*bitD i g x):=by
   have ht:0≤ ∑ i,(1/60)*(10*a i*f x+3*bitD i g x)^2:=
     Finset.sum_nonneg fun i _=>by positivity
   have h1:∀ i:Fin n,(1/60)*(10*a i*f x+3*bitD i g x)^2=
       a i*(f x*bitD i g x)+(5/3*f x^2)*a i^2+3/20*(bitD i g x*bitD i g x):=by
     intro i;(clear * -;grobner -abstractProof)
   simp only [h1,Finset.sum_add_distrib,← Finset.mul_sum] at ht
   have he:∑ i,a i*(f x*bitD i g x)= f x*q x:=by simp [q,Finset.mul_sum,mul_left_comm]
   have hc:(q x)^2≤ w*∑ i,bitD i g x*bitD i g x:=by
     simp only [← sq]
     exact Finset.sum_mul_sq_le_sq_mul_sq _ a (fun i=>bitD i g x)
   rw [he] at ht ⊢
   change 0≤ f x*q x+5/3*f x^2*w+_ at ht
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) ht+7/10*hc+1/70*sq_nonneg (5*f x+7*q x)
 have hx:=avg_nonneg h
 simp only [avg_add,avg_const_mul,avg_sum] at hx
 exact hx
end Light
namespace Light
abbrev young2 (a:Fin n→ ℝ) (f g:Cube n→ ℝ):
   2*up a f g≤(∑ i,a i^2)+avg (fun x=>f x^2)*dir g g:=by
 unfold up dir
 rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_le_sum
 intro i _
 have hc:(avg (fun x=>f x*bitD i g x))^2 ≤
     avg (fun x=>f x^2)*avg (fun x=>bitD i g x*bitD i g x):=by
   simp only [← sq,avg,mul_pow]
   rw [mul_mul_mul_comm,← sq]
   exact mul_le_mul_of_nonneg_left
     (Finset.sum_mul_sq_le_sq_mul_sq _ f (bitD i g)) (sq_nonneg _)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) sq_nonneg (a i-avg (fun x=>f x*bitD i g x))+hc
def fuse (f g:Cube n→ ℝ):=fun x=>1/4*f x+5/8*g x
lemma fu (a:Fin n→ ℝ) (f g z:Cube n→ ℝ):
   up a (fuse f g) z=1/4*up a f z+5/8*up a g z:=by
 unfold up fuse
 simp only [Finset.mul_sum,← Finset.sum_add_distrib,add_mul,avg_add]
 refine Finset.sum_congr rfl fun i _=>?_
 simp only [mul_assoc,avg_const_mul]
 (clear * -;grobner -abstractProof)
lemma fh (f g:Cube n→ ℝ) (S:Finset (Fin n)):
   fhat (fuse f g) S=1/4*fhat f S+5/8*fhat g S:=by
 simp only [fuse,fhat,add_mul,mul_assoc,avg_add,avg_const_mul]
abbrev upBound {ψ V:Cube n→ ℝ} {d:ℝ} (hψ:avg ψ=0) (hV:∀ x,V x=ψ x^2-d)
   (h2:avg (fun x=>ψ x^2)=d) (a:Fin n→ ℝ) (ha:∀ i,fhat ψ {i}=a i):
   let w:=∑ i,a i^2
   0≤5/4*up a V ψ+1/2*up a (rest ψ a) (rest ψ a)+
     (5/14+5/3*w)*avg (fun x=>fuse (rest ψ a) (rest V (fun i=>fhat V {i})) x^2)+
     (3/20+7/10*w+5/8*(d-w))*dir (cut ψ) (cut ψ):=by
 intro w
 have hv:avg V=0:=by rw [funext hV,avg_sub,h2,avg_const,sub_self]
 let b:=fun i:Fin n=>fhat V {i}
 have hb:∀ i,fhat V {i}=b i:=fun _=>rfl
 have h1:=youngAll a (fuse (rest ψ a) (rest V b)) (cut ψ)
 rw [fu] at h1
 have h0:=young2 b (rest ψ a) (cut ψ)
 rw [square_norm _ _ ha,h2] at h0
 have h2:=identity hψ hV hv a b ha hb
 have h3:up a (rest ψ a) (rest ψ a)=up a (rest ψ a) (cut ψ):=by
   rw [← cut_up hψ a a ha]
   have h4:=up_linear_zero a (remMean hψ a)
   have :up a (rest ψ a) (rest ψ a)=up a (rest ψ a) ψ-up a (rest ψ a) (linear a):=by
     simp only [up,rest,bitD,← Finset.sum_sub_distrib,← mul_sub,← avg_sub]
     refine Finset.sum_congr rfl fun i _=>?_
     congr 2;funext x;(clear * -;grobner -abstractProof)
   rw [this,h4,sub_zero]
 unfold w
 dsimp only at h1
 unfold b at *
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h1+5/8*h0-5/8*h2-1/2*h3
end Light
namespace Light
lemma one {f:Cube n→ ℝ} (a:Fin n→ ℝ) (ha:∀ i,fhat f {i}=a i) (S:Finset (Fin n)):
   fhat (linear a) S=if S.card=1 then fhat f S else 0:=by
 split
 next h =>
   obtain ⟨i,rfl⟩:=Finset.card_eq_one.mp h
   rw [linear_hat_one,ha]
 next h=>exact linear_hat_zero _ h
abbrev sqForm {d w:ℝ} (hd:d≤273/1000) (hw:0≤ w) (hw':w≤ d)
   (ψ V:Cube n→ ℝ) (hψ:avg ψ=0) (hv:avg V=0)
   (a:Fin n→ ℝ) (ha:∀ i,fhat ψ {i}=a i)
   (he:avg (fun x=>linear a x ^ 2)=w):
   0≤(1-d)*(55/64*dir ψ ψ-25/128*dir V ψ)+(9/64+55/64*d)*w-
     (39/64+25/64*d)*avg (fun x=>linear a x*V x)-avg (fun x=>ψ x^2)+
     4*gamma d 0*avg (fun x=>ψ x*V x)-
     1/2*(avg (fun x=>ψ x*V x)-3/2*avg (fun x=>linear a x*V x)+avg (fun x=>rest ψ a x^2))+
     gamma d w*(avg (fun x=>V x^2)+
       ∑ S:Finset (Fin n),wt (27/40) S.card*(2*fhat ψ S+fhat V S)^2)-
     (5/14+5/3*w)*avg (fun x=>fuse (rest ψ a) (rest V (fun i=>fhat V {i})) x^2)-
     (3/20+7/10*w+5/8*(d-w))*dir (cut ψ) (cut ψ):=by
 rw [show (9/64+55/64*d)*w=(9/64+55/64*d)*avg (fun x=>linear a x ^ 2) by rw [he]]
 rw [cut_dir,dir,dir,dirichlet,dirichlet]
 simp only [avg_mul_eq_sum_fhat,parseval,Finset.mul_sum,← Finset.sum_add_distrib,
   ←Finset.sum_sub_distrib]
 refine Finset.sum_nonneg fun S _=>?_
 unfold rest
 simp only [fh,fhat_sub,one a ha,one (f:=V) _ (fun _=>rfl)]
 by_cases hs:2≤ S.card
 · simp only [if_neg (show S.card ≠ 1 by omega)]
   have H:=mode hd hw hw' S.card hs (fhat ψ S) (fhat V S)
   unfold form gamma at H
   unfold gamma
   unfold tail
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) H
 rcases show S.card=0∨S.card=1 by omega with h|h
 · rw [Finset.card_eq_zero.mp h,← avg_center,← avg_center,hψ,hv]
   simp
 · rw [h]
   norm_num [wt,tail]
   have h0:0≤ gamma d w:=by unfold gamma;grind_linarith -abstractProof
   unfold gamma at h0 ⊢
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) mul_nonneg h0 (sq_nonneg (fhat V S))
end Light
namespace Light
abbrev contact {d:ℝ} (hd:0≤ d) (hd':d≤273/1000) (ψ V:Cube n→ ℝ)
   (hψ:avg ψ=0) (h2:avg (fun x=>ψ x^2)=d)
   (hV:∀ x,V x=ψ x^2-d) (hu:∀ x,0 < 1+ψ x)
   (hm:4*avg (fun x=>ψ x*V x)+avg (fun x=>V x^2) +
     (∑ S:Finset (Fin n),wt (27/40) S.card*(2*fhat ψ S+fhat V S)^2) < 0):
   d < (1-d)*∑ i,avg (fun x=>(bitD i ψ x)^2/(1+ψ x)):=by
 let a:=fun i:Fin n=>fhat ψ {i}
 let w:=∑ i,a i^2
 have hw:0≤ w:=by unfold w;positivity
 have ha:∀ i,fhat ψ {i}=a i:=fun _=>rfl
 have hw':w≤ d:=by
   have h:0≤ avg (fun x=>rest ψ a x ^ 2):=avg_nonneg fun x=>sq_nonneg _
   rw [square_norm ψ a ha,h2] at h;exact sub_nonneg.mp h
 have hv:avg V=0:=by rw [funext hV,avg_sub,h2,avg_const,sub_self]
 have hx:0 < 1-d:=by grind_linarith -abstractProof
 have h1:=energySum hx ψ V a hψ h2 hV ha hu
 have h3:=upBound hψ hV h2 a ha
 have h4:=sqForm hd' hw hw' ψ V hψ hv a ha (linear_norm a)
 rw [h2] at h4
 have hn:0≤ avg (fun x=>V x^2)+
     ∑ S:Finset (Fin n),wt (27/40) S.card*(2*fhat ψ S+fhat V S)^2:=by
   refine add_nonneg (avg_nonneg fun x=>sq_nonneg _) (Finset.sum_nonneg fun i _=>mul_nonneg ?_ (sq_nonneg _))
   exact sub_nonneg.mpr (one_le_pow₀ (by norm_num:(1:ℝ)≤(27/40:ℝ)⁻¹))
 have hg:0≤ w/(1-d)-w:=sub_nonneg.mpr ((le_div_iff₀ hx).mpr (by nlinarith («discharger»:=by clear * -;grobner -abstractProof)))
 have hi:=mul_nonneg hg hn
 have hj:=mul_neg_of_pos_of_neg (show 0 < gamma d 0+w/(1-d)/4 by unfold gamma;positivity) hm
 dsimp only at h1 h3
 have h5:=cubeIneq ψ V a hψ hV hu
 unfold gamma at h4 hj
 unfold w at *
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h1+h3+h4+1/2*h5+1/4*hi+hj
end Light
abbrev below82 {f:Cube n→ Bool} (hf:Balanced f)
   (hbase:0≤ gap (sgn f) (41/50))
   (a:ℝ) (ha:0 < a) (ha':a≤41/50):0≤ gap (sgn f) a:=by
 refine continuation hf (by norm_num:(41:ℝ)/50 < 1) hbase ?_ a ha ha'
 intro r hr hr' hzero hh
 let g:=sgn f
 let L:=bench r
 let U:=rad r g
 let ψ:=fun x=>U x/L-1
 have hL:0 < L:=by unfold L bench; positivity
 have hi:r < 1:=by grind_linarith -abstractProof
 have hu:∀ x,0 < 1+T r g x:=positive_post hf hr hi
 have he:∀ x,U x= L*(1+ψ x):=fun x=>by
   unfold ψ; rw [show 1+(U x / L - 1)= U x / L by (clear * -;grobner -abstractProof),mul_div_cancel₀ _ hL.ne']
 have hp:∀ x,0 < 1+ψ x:=fun x=>by
   have hx:0 < U x:=Real.sqrt_pos.mpr (hu x)
   rw [he] at hx
   exact pos_of_mul_pos_right hx hL.le
 have hu1:0 < 1+r:=by grind_linarith -abstractProof
 have hu2:0 < 1-r:=by grind_linarith -abstractProof
 have hsq:2*L^2-1=Real.sqrt (1+r)*Real.sqrt (1-r):=by
   unfold L bench
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [Real.sq_sqrt hu1.le,Real.sq_sqrt hu2.le]
 have hq:(2*L^2-1)^2=1-r^2:=by
   rw [hsq,mul_pow,Real.sq_sqrt hu1.le,Real.sq_sqrt hu2.le];(clear * -;grobner -abstractProof)
 have ht:0 < 2*L^2-1:=by rw [hsq];positivity
 have hl:393/500≤ L^2∧L^2≤1:=by
   constructor<;>nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [ht,hq,hr,hr']
 let D:=(1-L^2)/L^2
 have hd0:0≤ D:=div_nonneg (sub_nonneg.mpr hl.2) (sq_nonneg _)
 have hd1:D≤273/1000:=(div_le_iff₀ (by positivity:0 < L^2)).mpr (by linarith («discharger»:=by clear * -;grobner -abstractProof) [hl.1])
 have hstat:L^2*(1+D)=1:=by unfold D;field_simp;(clear * -;grobner -abstractProof)
 have hd:r^2=4*L^4*D:=by
   have hD:L^2*D=1-L^2:=by grind_linarith -abstractProof
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hq - 4*L^2*hD
 let V:=fun x=>ψ x^2-D
 have hf0:=mean_sgn hf
 have hzero':avg (rad r g)= L:=sub_eq_zero.mp hzero
 obtain ⟨h1,h2,h3⟩:=zero_stats hf0 hL hstat hu hzero' ψ he
 have hz:r^2 < 27/40:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hr,hr']
 have hm:=moment_neg hf0 (fun x=>bit_sq (f x)) hh hr hz hL hd ψ V h2 h3
 have hE:=Light.contact hd0 hd1 ψ V h1 h2 (fun _=>rfl) hp hm
 let Y:=∑ i,avg (fun x=>(bitD i ψ x)^2/(1+ψ x))
 change D < (1-D)*Y at hE
 change L^2*(1+D)=1 at hstat
 have hs:2*L^2-1= L^2*(1-D):=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [hstat]
 have hs':1-L^2= L^2*D:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [hstat]
 change (1-L^2)*L < (2*L^2-1)*energy U
 rw [energy_scale hL U ψ he,hs,hs']
 change L^2*D*L < L^2*(1-D)*(L*Y)
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_lt_mul_of_pos_left hE (show 0 < L^3 by positivity)]
abbrev avg_succ {n:ℕ} (g:Cube (n+1)→ ℝ):
   avg g=(avg (fun x:Cube n=>g (Fin.cons true x)) +
            avg (fun x:Cube n=>g (Fin.cons false x))) / 2:=by
 unfold avg
 let e:(Bool × Cube n) ≃ Cube (n+1):=
   { toFun:=fun p=>Fin.cons p.1 p.2
     invFun:=fun y=>(y 0,Fin.tail y)
     left_inv:=fun ⟨b,x⟩=>by ext<;>simp [Fin.tail]
     right_inv:=fun y=>Fin.cons_self_tail y }
 rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool]
 simp only [e,Equiv.coe_fn_mk]
 have hz:(2:ℝ) ^ (-((n+1:ℕ):ℤ))=(2:ℝ) ^ (-(n:ℤ)) / 2:=by
   rw [Nat.cast_add,Nat.cast_one,neg_add,zpow_add₀ (by norm_num:(2:ℝ) ≠ 0)]
   norm_num; (clear * -;grobner -abstractProof)
 rw [hz]
 grobner -abstractProof
abbrev T_succ_cons {n:ℕ} (σ:ℝ) (g:Cube (n+1)→ ℝ) (b:Bool) (x:Cube n):
   T σ g (Fin.cons b x) =
     T σ (fun y=>(g (Fin.cons true y)+g (Fin.cons false y)) / 2) x +
     (bit b * σ)*T σ (fun y=>(g (Fin.cons true y) - g (Fin.cons false y)) / 2) x:=by
 unfold T
 let e:(Bool × Cube n) ≃ Cube (n+1):=
   { toFun:=fun p=>Fin.cons p.1 p.2
     invFun:=fun y=>(y 0,Fin.tail y)
     left_inv:=fun ⟨c,y⟩=>by ext<;>simp [Fin.tail]
     right_inv:=fun y=>Fin.cons_self_tail y }
 rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Fintype.sum_bool]
 simp only [e,Equiv.coe_fn_mk]
 have hk:∀ (c:Bool) (y:Cube n),
     kernel σ (Fin.cons b x) (Fin.cons c y) =
       (if c= b then (1 + σ) / 2 else (1 - σ) / 2)*kernel σ x y:=fun c y=>by
   unfold kernel
   rw [Fin.prod_univ_succ]
   simp only [Fin.cons_zero,Fin.cons_succ]
 simp_rw [hk]
 rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun y _=>?_
 cases b<;>simp [bit]<;>(clear * -;grobner -abstractProof)
def secAt {n:ℕ} (f:Cube (n+1)→ Bool) (b:Bool):Cube n→ Bool:=
 fun x=>f (Fin.cons b x)
def mass {n:ℕ} (f:Cube n→ Bool):ℝ:=
 avg (fun x=>if f x then (1:ℝ) else 0)
def surplus {n:ℕ} (ρ:ℝ) (f:Cube n→ Bool):ℝ:=
 avg (fun x=>Real.sqrt (noise ρ f x)) - mass f
lemma mean_post {n:ℕ} (ρ:ℝ) (f:Cube n→ Bool):avg (noise ρ f)= mass f:=
 avg_T ρ _
lemma mass_step {n:ℕ} (f:Cube (n+1)→ Bool):
   mass f=(mass (secAt f true)+mass (secAt f false))/2:=
 avg_succ _
lemma post_step {n:ℕ} (ρ:ℝ) (f:Cube (n+1)→ Bool) (b:Bool) (x:Cube n):
   noise ρ f (Fin.cons b x) =
     (1+bit b * ρ)/2*noise ρ (secAt f true) x +
     (1 - bit b * ρ)/2*noise ρ (secAt f false) x:=by
 simp only [noise_eq_T,secAt]
 rw [T_succ_cons]
 simp only [div_eq_inv_mul,T_const_mul,T_add,T_sub]
 ring!
open OMA.S_arxiv_2410_10147
abbrev mix_step {n:ℕ} {ρ:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1)
   (f:Cube (n+1)→ Bool) (x:Cube n):
   let p:=(1-ρ)/2
   let r:=Real.sqrt (noise ρ (secAt f false) x)
   let u:=Real.sqrt (noise ρ (secAt f true) x)
   Real.sqrt (noise ρ f (Fin.cons false x))= mix p r u∧
   Real.sqrt (noise ρ f (Fin.cons true x))= mix p u r:=by
 dsimp only [mix]
 rw [Real.sq_sqrt (noise_nonneg hρ hρ' (secAt f false) x),
   Real.sq_sqrt (noise_nonneg hρ hρ' (secAt f true) x),post_step,post_step]
 simp only [bit,Bool.false_eq_true,if_false,if_true]
 constructor<;>congr 1<;>(clear * -;grobner -abstractProof)
open OMA.S_arxiv_2410_10147
def moment {n:ℕ} (ρ:ℝ) (K:ℝ→ ℝ) (f:Cube n→ Bool):=
 avg (fun x=>K (Real.sqrt (noise ρ f x)))
abbrev moment_step {n:ℕ} {ρ:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1)
   (f:Cube (n+1)→ Bool) (h:∀ x,secAt f false x≤ secAt f true x)
   (K G H:ℝ→ ℝ) {a b c:ℝ}
   (hstep:∀ r u:ℝ,0≤ r→ r≤ u→ u≤1 →
     a*G r+b*H u+c*(u^2-r^2)≤ K (mix ((1-ρ)/2) r u)+K (mix ((1-ρ)/2) u r)):
   a*moment ρ G (secAt f false)+b*moment ρ H (secAt f true)+
     c*(mass (secAt f true)-mass (secAt f false))≤2*moment ρ K f:=by
 let R:=fun (b:Bool) x=>Real.sqrt (noise ρ (secAt f b) x)
 have he:∀ x,a*G (R false x)+b*H (R true x)+
     c*(noise ρ (secAt f true) x-noise ρ (secAt f false) x) ≤
     K (Real.sqrt (noise ρ f (Fin.cons false x)))+K (Real.sqrt (noise ρ f (Fin.cons true x))):=by
   intro x
   have ht:R false x≤ R true x:=by
     apply Real.sqrt_le_sqrt
     rw [noise_eq_T,noise_eq_T]
     apply Finset.sum_le_sum
     intro y _
     apply mul_le_mul_of_nonneg_right _ (kernel_nonneg (by grind_linarith -abstractProof) hρ' x y)
     have hy:=h y
     dsimp only
     cases ha:secAt f false y<;>cases hb:secAt f true y<;>simp [ha,hb] at hy ⊢
     exact (show ¬ true≤ false by decide) hy |>.elim
   have hx:=hstep _ _ (Real.sqrt_nonneg _) ht
     (Real.sqrt_le_one.mpr (noise_le_one hρ hρ' _ _))
   obtain ⟨h1,h2⟩:=mix_step hρ hρ' f x
   unfold R at hx
   rw [Real.sq_sqrt (noise_nonneg hρ hρ' _ _),Real.sq_sqrt (noise_nonneg hρ hρ' _ _)] at hx
   rw [h1,h2]
   exact hx
 have hh:=avg_mono he
 rw [avg_add,avg_add,avg_const_mul,avg_const_mul,avg_const_mul,avg_sub,
   mean_post,mean_post,avg_add] at hh
 unfold moment
 rw [avg_succ (fun x=>K (Real.sqrt (noise ρ f x)))]
 unfold R at hh
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [hh]
end HalfOrder
namespace HalfOrder
open OMA.S_arxiv_2410_10147
end HalfOrder
namespace HalfOrder
open OMA.S_arxiv_2410_10147
namespace OrderStep
variable {n:ℕ}
def val (f:Cube n→ Bool) (x:Cube n):ℝ:=if f x then 1 else 0
def rank (x:Cube n):ℝ:=
 ∑ i,if x i then (n:ℝ)-i.val else 0
private structure Reflection (ρ:ℝ) (τ:Cube n→ Cube n):Prop where
 inv:Function.Involutive τ
 tie:∀ x,rank (τ x)= rank x→ τ x= x
 iso:∀ x y,kernel ρ (τ x) (τ y)= kernel ρ x y
 cmp:∀ x y,rank (τ x)≤ rank x→ rank (τ y)≤ rank y →
   kernel ρ x (τ y)≤ kernel ρ x y
def sort (τ:Cube n→ Cube n) (f:Cube n→ Bool) (x:Cube n):Bool:=by
 classical
 exact if rank (τ x)≤ rank x then max (f x) (f (τ x)) else min (f x) (f (τ x))
lemma root_shift {a b c d:ℝ} (ha:0≤ a) (hb:0≤ b) (hc:0≤ c)
   (hd:0≤ d) (hs:a+b= c+d) (hu:c≤ a) (hv:d≤ a):
   Real.sqrt a+Real.sqrt b≤ Real.sqrt c+Real.sqrt d:=by
 have he:a*b≤ c*d:=by
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv),congrArg (a * ·) hs]
 have h:=Real.sqrt_le_sqrt he
 rw [Real.sqrt_mul ha,Real.sqrt_mul hc] at h
 apply le_of_sq_le_sq _ (by positivity)
 rw [add_sq,add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb,Real.sq_sqrt hc,Real.sq_sqrt hd]
 grind_linarith -abstractProof
namespace Reflection
variable {τ:Cube n→ Cube n} {ρ:ℝ} (e:Reflection ρ τ)
include e
lemma sum_pair (f:Cube n→ ℝ):
   ∑ x,(f x+f (τ x))=2*(∑ x,f x):=by
 rw [Finset.sum_add_distrib,two_mul]
 exact congrArg _ (Equiv.sum_comp (Function.Involutive.toPerm _ e.inv) f)
lemma plus (f:Cube n→ Bool) (x:Cube n) (hx:rank (τ x)≤ rank x):
   val (sort τ f) x= max (val f x) (val f (τ x))∧
   val (sort τ f) (τ x)= min (val f x) (val f (τ x)):=by
 rcases hx.eq_or_lt with he|he
 · rw [e.tie x he]
   simp [val,sort,e.tie x he]
 simp only [sort,val,e.inv x,if_pos hx,if_neg (not_le.mpr he)]
 cases f x<;>cases f (τ x)<;>norm_num
lemma preserve (f:Cube n→ Bool) (x:Cube n):
   val (sort τ f) x+val (sort τ f) (τ x)= val f x+val f (τ x):=by
 rcases le_total (rank (τ x)) (rank x) with h|h
 · rw [(e.plus f x h).1,(e.plus f x h).2,max_add_min]
 have hz:=e.plus f (τ x) (by rw [e.inv x]; exact h)
 rw [e.inv x] at hz
 rw [hz.2,hz.1,min_add_max,add_comm]
lemma mass_eq (f:Cube n→ Bool):mass (sort τ f)= mass f:=by
 have h:=congrArg (fun g:Cube n→ ℝ=>∑ x,g x) (funext (e.preserve f))
 rw [e.sum_pair,e.sum_pair] at h
 exact congrArg ((2:ℝ)^(-(n:ℤ)) * ·) (mul_left_cancel₀ (by norm_num:(2:ℝ) ≠ 0) h)
abbrev score_le (f:Cube n→ Bool) (x:Cube n):
   rank x*val f x+rank (τ x)*val f (τ x) ≤
   rank x*val (sort τ f) x+rank (τ x)*val (sort τ f) (τ x):=by
 have ha (y) (hy:rank (τ y)≤ rank y):
     rank y*val f y+rank (τ y)*val f (τ y) ≤
     rank y*val (sort τ f) y+rank (τ y)*val (sort τ f) (τ y):=by
   have hh:val f y≤ val (sort τ f) y:=(e.plus f y hy).1.symm ▸ le_max_left _ _
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hh),
     congrArg (rank (τ y)* ·) (e.preserve f y)]
 rcases le_total (rank (τ x)) (rank x) with h|h
 · exact ha _ h
 have he:=ha (τ x) (by rw [e.inv x]; exact h)
 rw [e.inv x] at he
 grind_linarith -abstractProof
lemma ker (x y:Cube n):
   kernel ρ (τ x) y= kernel ρ x (τ y):=by
 simpa only [e.inv y] using e.iso x (τ y)
abbrev sum_noise (f:Cube n→ Bool) (x:Cube n):
   noise ρ (sort τ f) x+noise ρ (sort τ f) (τ x)= noise ρ f x+noise ρ f (τ x):=by
 have he (g:Cube n→ Bool):
     noise ρ g x+noise ρ g (τ x) =
     ∑ y,(val g y+val g (τ y))*kernel ρ x y:=by
   have h:noise ρ g (τ x)= ∑ y,val g (τ y)*kernel ρ x y:=by
     change ∑ y,val g y*kernel ρ (τ x) y= _
     rw [← Equiv.sum_comp (Function.Involutive.toPerm _ e.inv)]
     simp only [Function.Involutive.coe_toPerm,e.iso]
   simp_rw [h,add_mul,Finset.sum_add_distrib]
   rfl
 rw [he,he]
 simp_rw [e.preserve]
abbrev raised (f:Cube n→ Bool) (x:Cube n) (hx:rank (τ x)≤ rank x):
   noise ρ f x≤ noise ρ (sort τ f) x∧noise ρ f (τ x)≤ noise ρ (sort τ f) x:=by
 let row:=fun (g:Cube n→ Bool) z y=>val g y*kernel ρ z y+val g (τ y)*kernel ρ z (τ y)
 let g:=sort τ f
 have hp (y) (hy:rank (τ y)≤ rank y):
     row f x y≤ row g x y∧row f (τ x) y≤ row g x y:=by
   have ha:val f y≤ val g y:=by unfold g; rw [(e.plus f y hy).1]; exact le_max_left _ _
   have hb:val f (τ y)≤ val g y:=by unfold g; rw [(e.plus f y hy).1]; exact le_max_right _ _
   have h:=congrArg (· * kernel ρ x (τ y)) (e.preserve f y)
   change (val g y+val g (τ y))*_= _ at h
   have hl:=sub_nonneg.mpr (e.cmp x y hx hy)
   unfold row
   rw [e.iso,e.ker x y]
   constructor
   · linarith («discharger»:=by clear * -;grobner -abstractProof) only [h,mul_nonneg (sub_nonneg.mpr ha) hl]
   · linarith («discharger»:=by clear * -;grobner -abstractProof) only [h,mul_nonneg (sub_nonneg.mpr hb) hl]
 have hu (y):row f x y≤ row g x y∧row f (τ x) y≤ row g x y:=by
   rcases le_total (rank (τ y)) (rank y) with h|h
   · exact hp y h
   have h':=hp (τ y) (by rw [e.inv y]; exact h)
   have hrow (b z):row b z (τ y)= row b z y:=by unfold row; rw [e.inv y,add_comm]
   simpa only [hrow] using h'
 have he (a z):∑ y,row a z y=2*noise ρ a z:=e.sum_pair (fun y=>val a y*kernel ρ z y)
 have h1:=Finset.sum_le_sum (s:=Finset.univ) (fun y _=>(hu y).1)
 have h2:=Finset.sum_le_sum (s:=Finset.univ) (fun y _=>(hu y).2)
 rw [he,he] at h1 h2
 change noise ρ f x≤ noise ρ g x∧noise ρ f (τ x)≤ noise ρ g x
 constructor<;>linarith («discharger»:=by clear * -;grobner -abstractProof) only [h1,h2]
abbrev surplus_le (hρ:0≤ ρ) (hρ':ρ≤1) (f:Cube n→ Bool):
   surplus ρ (sort τ f)≤ surplus ρ f:=by
 let s:=fun (g:Cube n→ Bool) x=>Real.sqrt (noise ρ g x)
 let g:=sort τ f
 have he (x:Cube n) (hx:rank (τ x)≤ rank x):
     s g x+s g (τ x)≤ s f x+s f (τ x):=
   root_shift (noise_nonneg hρ hρ' _ _) (noise_nonneg hρ hρ' _ _)
     (noise_nonneg hρ hρ' _ _) (noise_nonneg hρ hρ' _ _) (e.sum_noise f x)
     (e.raised f x hx).1 (e.raised f x hx).2
 have hall (x:Cube n):s g x+s g (τ x)≤ s f x+s f (τ x):=by
   rcases le_total (rank (τ x)) (rank x) with hx|hx
   · exact he _ hx
   have hh:=he (τ x) (by rw [e.inv x]; exact hx)
   rw [e.inv x] at hh; linarith («discharger»:=by clear * -;grobner -abstractProof) only [hh]
 have hl:=Finset.sum_le_sum (s:=Finset.univ) (fun x _=>hall x)
 rw [e.sum_pair,e.sum_pair] at hl
 unfold surplus
 rw [e.mass_eq]
 exact sub_le_sub (mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left hl (by norm_num))
   (two_zpow_neg_pos n).le) le_rfl
end Reflection
def score (f:Cube n→ Bool):=∑ x,rank x*val f x
abbrev score_sorted {τ:Cube n→ Cube n} {ρ:ℝ} (e:Reflection ρ τ)
   (f:Cube n→ Bool) (h:score (sort τ f)≤ score f) (x:Cube n) (hx:rank (τ x) < rank x):
   f (τ x)≤ f x:=by
 by_contra hn
 have hh:val f x < val f (τ x):=by
   unfold val
   cases h1:f x<;>cases h2:f (τ x)<;>simp [h1,h2] at hn ⊢
 have ht:=Finset.sum_lt_sum (s:=Finset.univ) (fun y _=>e.score_le f y)
   (show ∃ y ∈ Finset.univ,rank y*val f y+rank (τ y)*val f (τ y) <
       rank y*val (sort τ f) y+rank (τ y)*val (sort τ f) (τ y) from by
     refine ⟨x,Finset.mem_univ _,?_⟩
     rw [(e.plus f x hx.le).1,(e.plus f x hx.le).2,max_eq_right hh.le,min_eq_left hh.le]
     linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hh)])
 rw [e.sum_pair,e.sum_pair] at ht
 unfold score at h
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [ht,h]
lemma minimal {ρ:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1) (f:Cube n→ Bool):
   ∃ g:Cube n→ Bool,mass g= mass f∧surplus ρ g≤ surplus ρ f∧
     ∀ τ:Cube n→ Cube n,Reflection ρ τ→ ∀ x,rank (τ x) < rank x→ g (τ x)≤ g x:=by
 classical
 let S:=Finset.univ.filter (fun g:Cube n→ Bool=>mass g= mass f∧surplus ρ g≤ surplus ρ f)
 have ht (g):g ∈ S↔mass g= mass f∧surplus ρ g≤ surplus ρ f:=by simp [S]
 obtain ⟨g,hg,he⟩:=Finset.exists_max_image S score ⟨f,(ht f).mpr ⟨rfl,le_rfl⟩⟩
 obtain ⟨hm,hs⟩:=(ht g).mp hg
 refine ⟨g,hm,hs,fun τ e=>score_sorted e g (he _ ?_)⟩
 exact (ht _).mpr ⟨(e.mass_eq g).trans hm,(e.surplus_le hρ hρ' g).trans hs⟩
lemma product_mono {ρ:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1) (x y z:Cube n)
   (h:∀ i,z i= y i∨y i= x i):kernel ρ x z≤ kernel ρ x y:=by
 unfold kernel
 apply Finset.prod_le_prod
 · intro i _; split<;>grind_linarith -abstractProof
 · intro i _
   rcases h i with he|he
   · rw [he]
   rw [if_pos he]
   split<;>grind_linarith -abstractProof
lemma flip_gap (i:Fin n) (x:Cube n):
   rank (flipAt i x) - rank x =
   (if x i then -1 else 1)*((n:ℝ)-i.val):=by
 unfold rank
 rw [← Finset.sum_sub_distrib,Finset.sum_eq_single i]
 · cases h:x i<;>simp [flipAt,h]
 · intro j _ hj; simp [flipAt,hj]
 · simp
lemma flip_rank (i:Fin n) (x:Cube n):
   rank (flipAt i x) < rank x↔x i= true:=by
 have h:=flip_gap i x
 have hi:(i.val:ℝ) < n:=by exact_mod_cast i.isLt
 cases e:x i<;>simp [e] at h ⊢<;>grind_linarith -abstractProof
abbrev flip_reflect {ρ:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1) (i:Fin n):
   Reflection ρ (flipAt i):=by
 have he (x:Cube n):rank (flipAt i x) ≠ rank x:=by
   have h:=flip_gap i x
   have hi:(i.val:ℝ) < n:=by exact_mod_cast i.isLt
   cases e:x i<;>simp [e] at h<;>grind_linarith -abstractProof
 refine ⟨flip_twice i,fun x e=>(he x e).elim,?_,?_⟩
 · intro x y
   unfold kernel
   apply Finset.prod_congr rfl
   intro j _
   by_cases hj:j= i<;>simp [flipAt,hj]
 · intro x y hx hy
   apply product_mono hρ hρ'
   intro j
   by_cases hj:j= i
   · right; rw [hj,(flip_rank i x).mp (lt_of_le_of_ne hx (he x)),
       (flip_rank i y).mp (lt_of_le_of_ne hy (he y))]
   left; simp [flipAt,hj]
def switchAt (i j:Fin n) (x:Cube n):Cube n:=fun k=>x (Equiv.swap i j k)
lemma switch_twice (i j:Fin n):Function.Involutive (switchAt i j):=by
 intro x; ext k; simp [switchAt]
lemma switch_same {i j:Fin n} {x:Cube n} (h:x i= x j):
   switchAt i j x= x:=by
 ext k
 by_cases hi:k= i
 · simp [switchAt,hi,h]
 by_cases hj:k= j
 · simp [switchAt,hj,h]
 simp [switchAt,Equiv.swap_apply_of_ne_of_ne hi hj]
lemma switch_gap {i j:Fin n} (hij:i < j) (x:Cube n):
   rank (switchAt i j x) - rank x =
   ((if x j then 1 else 0) - (if x i then 1 else 0))*((j.val:ℝ)-i.val):=by
 unfold rank
 rw [← Finset.sum_sub_distrib,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
   Finset.sum_eq_single j]
 · cases hi:x i<;>cases hj:x j<;>simp [switchAt,hi,hj]
 · intro k hk hkj
   have hki:=(Finset.mem_erase.mp hk).1
   simp [switchAt,Equiv.swap_apply_of_ne_of_ne hki hkj]
 simp [hij.ne']
lemma switch_rank {i j:Fin n} (hij:i < j) (x:Cube n):
   rank (switchAt i j x) < rank x↔x i= true∧x j= false:=by
 have h:=switch_gap hij x
 have hi:(i.val:ℝ) < j.val:=by exact_mod_cast (show i.val < j.val from hij)
 cases ei:x i<;>cases ej:x j<;>simp [ei,ej] at h ⊢<;>grind_linarith -abstractProof
abbrev switch_reflect {ρ:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1) {i j:Fin n} (hij:i < j):
   Reflection ρ (switchAt i j):=by
 have ht (x:Cube n) (he:rank (switchAt i j x)= rank x):switchAt i j x= x:=by
   apply switch_same
   have h:=switch_gap hij x
   have hi:(i.val:ℝ) < j.val:=by exact_mod_cast (show i.val < j.val from hij)
   cases ei:x i<;>cases ej:x j<;>simp [ei,ej] at h ⊢<;>grind_linarith -abstractProof
 have hi (x y:Cube n):kernel ρ (switchAt i j x) (switchAt i j y)= kernel ρ x y:=
   Equiv.prod_comp (Equiv.swap i j) (fun k=>if y k= x k then (1+ρ)/2 else (1-ρ)/2)
 refine ⟨switch_twice i j,ht,hi,?_⟩
 intro x y hx hy
 rcases hx.eq_or_lt with e|e
 · have h:=hi x y
   rw [ht x e] at h
   exact h.le
 rcases hy.eq_or_lt with f|f
 · rw [ht y f]
 obtain ⟨hx1,hx2⟩:=(switch_rank hij x).mp e
 obtain ⟨hy1,hy2⟩:=(switch_rank hij y).mp f
 apply product_mono hρ hρ'
 intro k
 by_cases hk:k= i
 · exact Or.inr (by rw [hk,hx1,hy1])
 by_cases hk':k= j
 · exact Or.inr (by rw [hk',hx2,hy2])
 exact Or.inl (by simp [switchAt,Equiv.swap_apply_of_ne_of_ne hk hk'])
def Ordered (g:Cube n→ Bool):Prop:=
 (∀ i x,x i= true→ g (flipAt i x)≤ g x)∧
 (∀ i j,i < j→ ∀ x,x i= true→ x j= false→ g (switchAt i j x)≤ g x)
lemma sorted {ρ:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1) (f:Cube n→ Bool):
   ∃ g:Cube n→ Bool,mass g= mass f∧surplus ρ g≤ surplus ρ f∧Ordered g:=by
 obtain ⟨g,hg,hs,hm⟩:=minimal hρ hρ' f
 exact ⟨g,hg,hs,fun i x h=>hm _ (flip_reflect hρ hρ' i) x ((flip_rank i x).mpr h),
   fun i j h x a b=>hm _ (switch_reflect hρ hρ' h) x ((switch_rank h x).mpr ⟨a,b⟩)⟩
abbrev cut_ordered {g:Cube (n+1)→ Bool} (hg:Ordered g) (b:Bool):
   Ordered (secAt g b):=by
 constructor
 · intro i x h
   have he:Fin.cons b (flipAt i x)= flipAt i.succ (Fin.cons b x):=by
     ext j
     cases j using Fin.cases with
     | zero=>simp [flipAt,(Fin.succ_ne_zero i).symm]
     | succ j=>simp [flipAt]
   unfold secAt
   rw [he]
   exact hg.1 i.succ _ (by simpa)
 intro i j hij x hx hy
 have he:Fin.cons b (switchAt i j x)= switchAt i.succ j.succ (Fin.cons b x):=by
   ext k
   cases k using Fin.cases with
   | zero=>simp [switchAt,Equiv.swap_apply_def,(Fin.succ_ne_zero i).symm,(Fin.succ_ne_zero j).symm]
   | succ k=>
     by_cases hi:k= i
     · simp [hi,switchAt]
     by_cases hj:k= j
     · simp [hj,switchAt]
     simp [switchAt,Equiv.swap_apply_def,hi,hj]
 unfold secAt
 rw [he]
 exact hg.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) _ (by simpa) (by simpa)
lemma cut_mono {g:Cube (n+1)→ Bool} (hg:Ordered g) (x:Cube n):
   secAt g false x≤ secAt g true x:=by
 have h:=hg.1 0 (Fin.cons true x) (by simp)
 have he:flipAt 0 (Fin.cons true x)= Fin.cons false x:=by
   ext k; cases k using Fin.cases<;>simp [flipAt]
 rw [he] at h
 exact h
abbrev cut_mid {g:Cube (n+2)→ Bool} (hg:Ordered g) (x:Cube n):
   secAt (secAt g false) true x≤ secAt (secAt g true) false x:=by
 let k:=(0:Fin (n+1)).succ
 let y:=(Fin.cons true (Fin.cons false x):Cube (n+2))
 have h:=hg.2 0 k (Fin.succ_pos _) y (by simp [y]) (by simp [y,k])
 have he:switchAt 0 k y= Fin.cons false (Fin.cons true x):=by
   ext j
   cases j using Fin.cases with
   | zero=>simp [switchAt,k,y]
   | succ j=>
     cases j using Fin.cases with
     | zero=>simp [switchAt,k,y]
     | succ j=>
       have he:j.succ.succ ≠ k:=by unfold k; simp only [ne_eq,Fin.succ_inj]; exact Fin.succ_ne_zero _
       rw [switchAt,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) he]; simp [y]
 rw [he] at h
 exact h
lemma mass_mono {f g:Cube n→ Bool} (h:∀ x,f x≤ g x):mass f≤ mass g:=by
 apply avg_mono
 intro x
 have hx:=h x
 cases a:f x<;>cases b:g x<;>simp [a,b] at hx ⊢
 exact (show ¬ true≤ false by decide) hx |>.elim
lemma mass_range (f:Cube n→ Bool):0≤ mass f∧mass f≤1:=by
 constructor
 · exact avg_nonneg fun _=>by split<;>norm_num
 apply le_trans _ (avg_const (n:=n) 1).le
 apply avg_mono
 intro x; split<;>norm_num
def bias (f:Cube n→ Bool):=2*mass f-1
def inf₁:{m:ℕ}→ (Cube m→ Bool)→ ℝ
 | 0,_=>0
 | _+1,g=>mass (secAt g true)-mass (secAt g false)
end OrderStep
end HalfOrder
namespace HalfOrder.OrderStep
open OMA.S_arxiv_2410_10147
variable {n:ℕ}
def Rising (f:Cube n→ Bool):Prop:=
 ∀ i x,x i= true→ f (flipAt i x)≤ f x
lemma rising_cut {f:Cube (n+1)→ Bool} (hf:Rising f) (b:Bool):
   Rising (secAt f b):=by
 intro i x h
 have he:Fin.cons b (flipAt i x)= flipAt i.succ (Fin.cons b x):=by
   ext j
   cases j using Fin.cases<;>simp [flipAt,(Fin.succ_ne_zero i).symm]
 unfold secAt
 rw [he]
 exact hf i.succ _ (by simpa)
lemma rising_mono {f:Cube (n+1)→ Bool} (hf:Rising f) (x:Cube n):
   secAt f false x≤ secAt f true x:=by
 have h:=hf 0 (Fin.cons true x) (by simp)
 have e:flipAt 0 (Fin.cons true x)= Fin.cons false x:=by
   ext k; cases k using Fin.cases<;>simp [flipAt]
 rw [e] at h
 exact h
lemma rising_switch {f:Cube n→ Bool} (hf:Rising f) (i j:Fin n):
   Rising (f ∘ switchAt i j):=by
 intro k x h
 have he:switchAt i j (flipAt k x)= flipAt (Equiv.swap i j k) (switchAt i j x):=by
   ext a
   simp [switchAt,flipAt,Equiv.swap_apply_eq_iff]
 simp only [Function.comp_apply,he]
 apply hf
 simp [switchAt,h]
lemma sw_avg (i j:Fin n) (g:Cube n→ ℝ):
   avg (fun x=>g (switchAt i j x))= avg g:=by
 unfold avg
 exact congrArg _ (Equiv.sum_comp (Function.Involutive.toPerm _ (switch_twice i j)) g)
abbrev sw_moment (ρ:ℝ) (K:ℝ→ ℝ) (f:Cube n→ Bool) (i j:Fin n):
   moment ρ K (f ∘ switchAt i j)= moment ρ K f:=by
 have hn (x:Cube n):noise ρ (f ∘ switchAt i j) x= noise ρ f (switchAt i j x):=by
   have hi (y:Cube n):kernel ρ (switchAt i j x) (switchAt i j y)= kernel ρ x y:=
     Equiv.prod_comp (Equiv.swap i j) (fun k=>if y k= x k then (1+ρ)/2 else (1-ρ)/2)
   symm
   change ∑ y,val f y*kernel ρ (switchAt i j x) y= _
   rw [← Equiv.sum_comp (Function.Involutive.toPerm _ (switch_twice i j))]
   apply Finset.sum_congr rfl
   intro y _
   change val f (switchAt i j y)*kernel ρ (switchAt i j x) (switchAt i j y)= _
   rw [hi]
   rfl
 unfold moment
 simp only [hn]
 exact sw_avg i j (fun x=>K (Real.sqrt (noise ρ f x)))
def levelOne (f:Cube n→ Bool) (i:Fin n):=
 avg (fun x=>bit (f x)*bit (x i))
lemma avg_bit (f:Cube n→ Bool):avg (fun x=>bit (f x))= bias f:=by
 have h:(fun x=>bit (f x))= fun x=>2*val f x-1:=by
   funext x; cases h:f x<;>norm_num [val,bit,h]
 rw [h,avg_sub,avg_const_mul,avg_const]
 rfl
abbrev levelOne_sw (f:Cube (n+1)→ Bool) (i:Fin (n+1)):
   levelOne f i= inf₁ (f ∘ switchAt 0 i):=by
 let g:=f ∘ switchAt 0 i
 have e:levelOne f i= levelOne g 0:=by
   rw [levelOne,← sw_avg 0 i,levelOne]
   simp [g,switchAt]
 rw [e,levelOne,avg_succ]
 change (avg (fun x=>bit (secAt g true x)*bit true)+
   avg (fun x=>bit (secAt g false x)*bit false))/2= inf₁ g
 have ht:bit true=1:=rfl
 have hh:bit false= -1:=rfl
 simp only [ht,hh,mul_one,mul_neg_one]
 have hn (r:Cube n→ ℝ):avg (fun x=>-r x)= -avg r:=by
   simp [avg,Finset.sum_neg_distrib]
 rw [hn,avg_bit,avg_bit,bias,bias,inf₁]
 (clear * -;grobner -abstractProof)
abbrev sum_three (f:Cube (n+3)→ Bool):
   let j:=(0:Fin (n+2)).succ
   let k:=(0:Fin (n+1)).succ.succ
   levelOne f 0+levelOne f j+levelOne f k+|bias f|≤3/2:=by
 intro j k
 let w:=fun x:Cube (n+3)=>bit (x 0)+bit (x j)+bit (x k)
 have hm (a:ℝ) (ha:a=1∨a= -1):avg (fun x=>|w x+a|)=3/2:=by
   rw [avg_succ,avg_succ,avg_succ]
   simp only [w,j,k,Fin.cons_zero,Fin.cons_succ]
   rw [avg_succ,avg_succ,avg_succ,avg_succ]
   rcases ha with rfl|rfl<;>norm_num [Fin.cons_zero,bit,avg_const]
 have h (a:ℝ) (ha:a=1∨a= -1):
     levelOne f 0+levelOne f j+levelOne f k+a*bias f≤3/2:=by
   have hle (x:Cube (n+3)):
       bit (f x)*bit (x 0)+bit (f x)*bit (x j)+bit (f x)*bit (x k)+a*bit (f x) ≤
       |w x+a|:=by
     rw [show bit (f x)*bit (x 0)+bit (f x)*bit (x j)+bit (f x)*bit (x k)+a*bit (f x)=
       bit (f x)*(w x+a) by unfold w;(clear * -;grobner -abstractProof)]
     cases e:f x
     · change (-1:ℝ)*_≤ _
       rw [neg_one_mul]
       exact neg_le_abs _
     · change (1:ℝ)*_≤ _
       rw [one_mul]
       exact le_abs_self _
   have hv:=avg_mono hle
   rw [avg_add,avg_add,avg_add,avg_const_mul,avg_bit,hm a ha] at hv
   exact hv
 rcases le_total 0 (bias f) with e|e
 · rw [abs_of_nonneg e];simpa using h 1 (.inl rfl)
 rw [abs_of_nonpos e];simpa using h (-1) (.inr rfl)
abbrev choose_small (f:Cube (n+3)→ Bool) (hf:Rising f)
   (ρ:ℝ) (K:ℝ→ ℝ):
   ∃ g:Cube (n+3)→ Bool,Rising g∧bias g=bias f∧moment ρ K g=moment ρ K f∧
     3*inf₁ g+|bias f|≤3/2:=by
 have h:=sum_three f
 have hx:∃ i,3*levelOne f i + |bias f|≤3/2:=by
   by_contra! hj
   dsimp only at h
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [h,hj 0,hj (0:Fin (n+2)).succ,hj (0:Fin (n+1)).succ.succ]
 obtain ⟨i,hi⟩:=hx
 rw [levelOne_sw] at hi
 refine ⟨_,rising_switch hf 0 i,?_,sw_moment ρ K f 0 i,hi⟩
 unfold bias
 rw [show mass (f ∘ switchAt 0 i)=mass f from sw_avg 0 i (val f)]
def Propagate (p s:ℝ) (P:ℝ→ ℝ) (J:ℝ→ ℝ→ ℝ):Prop:=
 ∀ m x:ℝ,0≤ x→ |m|+x≤1→ 3*x+|m|≤3/2 →
   ∃ v a b c d:ℝ,0 < v∧0≤ a∧0≤ b∧
     2*v*P m≤ a*P (m-x)+b*P (m+x)+2*c*x-d*(1+m+x)∧
     ∀ r t:ℝ,0≤ r→ r≤ t→ t≤1 →
       a*J (m-x) r+(b*J (m+x) t-s*d*t^2)+s*c*(t^2-r^2) ≤
         v*(J m (mix p r t)+J m (mix p t r))
abbrev small_rec {ρ s:ℝ} {J:ℝ→ ℝ→ ℝ} {P:ℝ→ ℝ}
   (hρ:0≤ ρ) (hρ':ρ≤1) (hs:0≤ s)
   (hstep:Propagate ((1-ρ)/2) s P J)
   (hbase:∀ (k:ℕ),k≤2→ ∀ f:Cube k→ Bool,Rising f →
     s*P (bias f)≤2*moment ρ (J (bias f)) f)
   (f:Cube n→ Bool) (hf:Rising f):
   s*P (bias f)≤2*moment ρ (J (bias f)) f:=by
 induction n with
 | zero=>exact hbase 0 (by decide) f hf
 | succ n ih=>
   match n with
   | 0=>exact hbase 1 (by decide) f hf
   | 1=>exact hbase 2 (by decide) f hf
   | n+2=>
     obtain ⟨g,hg,hb,he,hk⟩:=choose_small f hf ρ (J (bias f))
     rw [← he,← hb]
     rw [← hb] at hk
     have hlo:=ih _ (rising_cut hg false)
     have hhi:=ih _ (rising_cut hg true)
     have hl:bias (secAt g false)= bias g - inf₁ g:=by
       rw [bias,bias,inf₁,mass_step g];(clear * -;grobner -abstractProof)
     have hr:bias (secAt g true)= bias g+inf₁ g:=by
       rw [bias,bias,inf₁,mass_step g];(clear * -;grobner -abstractProof)
     rw [hl] at hlo
     rw [hr] at hhi
     have hx:0≤ inf₁ g:=by
       rw [inf₁]
       exact sub_nonneg.mpr (mass_mono (rising_mono hg))
     have hm:|bias g|+inf₁ g≤1:=by
       rw [← le_sub_iff_add_le,abs_le]
       constructor<;>linarith only [hl,hr,
         show -1≤ bias (secAt g false) by
           unfold bias; linarith only [mass_range (secAt g false)],
         show bias (secAt g true)≤1 by
           unfold bias; linarith only [mass_range (secAt g true)]]
     obtain ⟨v,a,b,c,d,hv,ha,hb,hp,hpair⟩:=hstep _ _ hx hm hk
     have ht:=moment_step hρ hρ' g (rising_mono hg) (fun t=>v*J (bias g) t)
       (J (bias g-inf₁ g)) (fun t=>b*J (bias g+inf₁ g) t-s*d*t^2) (a:=a) (b:=1) (c:=s*c)
       (by intro r t h₁ h₂ h₃;rw [one_mul,← mul_add];exact hpair r t h₁ h₂ h₃)
     rw [show moment ρ (fun t=>v*J (bias g) t) g=v*moment ρ (J (bias g)) g
       from avg_const_mul _ _] at ht
     have eh (F:ℝ→ ℝ) (f:Cube (n+2)→ Bool) :
         moment ρ (fun t=>b*F t-s*d*t^2) f =
         b*moment ρ F f-s*d*mass f:=by
       simp only [moment,Real.sq_sqrt (noise_nonneg hρ hρ' _ _),avg_sub,avg_const_mul,mean_post]
     rw [one_mul,eh] at ht
     change _ + _ + _*inf₁ g≤ _ at ht
     have er:2*mass (secAt g true)=1+bias g+inf₁ g:=by
       rw [add_assoc,← hr,bias]
       (clear * -;grobner -abstractProof)
     apply le_of_mul_le_mul_left _ hv
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) ht+s/2*hp+a/2*hlo+b/2*hhi+s*d/2*er
def SmallTests (p s:ℝ) (P:ℝ→ ℝ) (J:ℝ→ ℝ→ ℝ):Prop:=
 s*P (-1)≤2*J (-1) 0∧s*P 1≤2*J 1 1∧
 s*P 0≤ J 0 (Real.sqrt p)+J 0 (Real.sqrt (1-p))∧
 2*s*P (-1/2)≤ J (-1/2) (Real.sqrt (p^2))+2*J (-1/2) (Real.sqrt (p*(1-p)))+
   J (-1/2) (Real.sqrt ((1-p)^2))∧
 2*s*P (1/2)≤ J (1/2) (Real.sqrt (1-p^2))+2*J (1/2) (Real.sqrt (1-p*(1-p)))+
   J (1/2) (Real.sqrt (1-(1-p)^2))
def channel2 (p a b c d:ℝ):=
 (1-p)^2*a+p*(1-p)*(b+c)+p^2*d
abbrev two_test {s p:ℝ} {P:ℝ→ ℝ} {J:ℝ→ ℝ→ ℝ}
   (h:SmallTests p s P J)
   (a b c d:Bool) (hab:a≤ b) (hac:a≤ c) (hbd:b≤ d) (hcd:c≤ d):
   let A:=if a then (1:ℝ) else 0
   let B:=if b then (1:ℝ) else 0
   let C:=if c then (1:ℝ) else 0
   let D:=if d then (1:ℝ) else 0
   let m:=(A+B+C+D)/2-1
   let G:=fun r=>J m (Real.sqrt r)
   2*s*P m≤ G (channel2 p A B C D)+G (channel2 p B A D C)+
     G (channel2 p C D A B)+G (channel2 p D C B A):=by
 obtain ⟨hm,hp,h₀,h₁,h₂⟩:=h
 have ha:¬ true≤ false:=by decide
 cases a<;>cases b<;>cases c<;>cases d <;>
   simp only [ha,Bool.false_eq_true,if_false,if_true] at hab hac hbd hcd ⊢
 all_goals
   unfold channel2
   ring_nf at *
   try simp only [Real.sqrt_one,Real.sqrt_zero]
   grind_linarith -abstractProof
def zCube:Cube 0:=fun i=>Fin.elim0 i
def bin (a b:Bool):Cube 2:=Fin.cons a (Fin.cons b zCube:Cube 1)
lemma avg_zero (g:Cube 0→ ℝ):avg g= g zCube:=by
 have h:g= fun _=>g zCube:=funext fun x=>congrArg g (Subsingleton.elim _ _)
 conv=>lhs; rw [h,avg_const]
lemma avg_two (g:Cube 2→ ℝ):4*avg g =
   g (bin false false)+g (bin false true)+g (bin true false)+g (bin true true):=by
 rw [avg_succ,avg_succ,avg_succ,avg_zero,avg_zero,avg_zero,avg_zero]
 unfold bin
 (clear * -;grobner -abstractProof)
lemma noise_two (ρ:ℝ) (f:Cube 2→ Bool) (a b:Bool):
   noise ρ f (bin a b)= channel2 ((1-ρ)/2) (val f (bin a b)) (val f (bin a (!b)))
     (val f (bin (!a) b)) (val f (bin (!a) (!b))):=by
 have h (g:Cube 0→ Bool):noise ρ g zCube= val g zCube:=by
   have he:g= fun _=>g zCube:=funext fun x=>congrArg g (Subsingleton.elim _ _)
   conv=>lhs; rw [he]
   exact T_const ρ _ _
 unfold bin channel2
 rw [post_step,post_step,post_step,h,h,h,h]
 cases a<;>cases b<;>simp only [Bool.not_true,Bool.not_false,bit,
   Bool.false_eq_true,if_false,if_true,val,secAt]<;>ring!
abbrev base_two {ρ s:ℝ} {P:ℝ→ ℝ} {J:ℝ→ ℝ→ ℝ}
   (h:SmallTests ((1-ρ)/2) s P J)
   (f:Cube 2→ Bool) (hf:Rising f):
   s*P (bias f)≤2*moment ρ (J (bias f)) f:=by
 have h₁ (a:Bool):f (bin a false)≤ f (bin a true):=by
   have hc:=rising_cut hf a
   exact rising_mono hc zCube
 have h₂ (b:Bool):f (bin false b)≤ f (bin true b):=
   rising_mono hf (Fin.cons b zCube)
 have ht:=two_test h _ _ _ _ (h₁ false) (h₂ false) (h₂ true) (h₁ true)
 let m:=(val f (bin false false)+val f (bin false true)+val f (bin true false)+
   val f (bin true true))/2-1
 have e:bias f= m:=by
   change 2*avg (val f)-1=m
   unfold m
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [avg_two (val f)]
 rw [e]
 let g:=fun x=>J m (Real.sqrt (noise ρ f x))
 have h':2*s*P m≤ g (bin false false)+g (bin false true)+g (bin true false)+g (bin true true):=by
   unfold g
   rw [noise_two,noise_two,noise_two,noise_two]
   exact ht
 rw [← avg_two] at h'
 change _≤2*avg g
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [h']
def pad (f:Cube n→ Bool):Cube (n+1)→ Bool:=fun x=>f (Fin.tail x)
abbrev pad_up (f:Cube n→ Bool) (hf:Rising f) (ρ:ℝ) (K:ℝ→ ℝ):
   Rising (pad f)∧bias (pad f)=bias f∧moment ρ K (pad f)=moment ρ K f:=by
 have he (a:Bool):secAt (pad f) a= f:=by
   ext x; simp [pad,secAt]
 refine ⟨?_,by rw [bias,mass_step,he,he,bias];(clear * -;grobner -abstractProof),?_⟩
 · intro i x hx
   unfold pad
   cases i using Fin.cases with
   | zero=>
     rw [show Fin.tail (flipAt 0 x)=Fin.tail x by ext k;simp [Fin.tail,flipAt]]
   | succ i=>
     rw [show Fin.tail (flipAt i.succ x)=flipAt i (Fin.tail x) by ext k;simp [Fin.tail,flipAt]]
     exact hf i _ hx
 have hn (a:Bool) (x:Cube n):noise ρ (pad f) (Fin.cons a x)=noise ρ f x:=by
   rw [post_step,he,he];(clear * -;grobner -abstractProof)
 unfold moment
 rw [avg_succ]
 simp only [hn]
 (clear * -;grobner -abstractProof)
abbrev small_start {ρ s:ℝ} {P:ℝ→ ℝ} {J:ℝ→ ℝ→ ℝ}
   (h:SmallTests ((1-ρ)/2) s P J) (k:ℕ) (hk:k≤2) (f:Cube k→ Bool) (hf:Rising f):
   s*P (bias f)≤2*moment ρ (J (bias f)) f:=by
 have step {j:ℕ} (g:Cube j→ Bool) (hg:Rising g)
     (hp:∀ e:Cube (j+1)→ Bool,Rising e→ s*P (bias e)≤2*moment ρ (J (bias e)) e):
     s*P (bias g)≤2*moment ρ (J (bias g)) g:=by
   obtain ⟨hr,hb,he⟩:=pad_up g hg ρ (J (bias g))
   have hh:=hp (pad g) hr
   rwa [hb,he] at hh
 interval_cases k
 · exact step f hf fun g hg=>step g hg (base_two h)
 · exact step f hf (base_two h)
 exact base_two h f hf
end HalfOrder.OrderStep
namespace HalfOrder.OrderStep
def hc6 (s k t:ℝ):=t-t^2+s*k*(t^2-t^6)
def prodS (s:ℝ):=s*(1+s/2)
def rootTest (s y N Q:ℝ) :=
 let J:=(1+y)*Q+s/2*(1-y)^2*N
 s*(1+s/2)^2*(1+y)^2*Q^4-N*J*(2*y*Q^2+s*(1-y)^2*N*J)
set_option maxHeartbeats 1200000 in
private abbrev rootBound {p s y N Q:ℝ} (hp:0≤ p) (hp':p≤1)
   (hs:0≤ s) (hz:p*(1-p)=(prodS s)^2) (hy:0≤ y)
   (hn:0≤ N) (hq:0 < Q) (h:0≤ rootTest s y N Q) :
   s*(1-y)^2*N≤ Q*(mix p y 1+mix p 1 y - y - 1):=by
 let d:=mix p y 1+mix p 1 y - y - 1
 have hd:0≤ d:=by
   unfold d
   linarith only [mix_lo (r:=y) (t:=1) hp hp',mix_lo (r:=1) (t:=y) hp hp']
 have hm (a b:ℝ):mix p a b ^ 2=(1-p)*a^2+p*b^2:=by
   have:=sub_nonneg.mpr hp'
   exact Real.sq_sqrt (by positivity)
 have hx:=new_prod (A:=y) (B:=1) (d:=Real.sqrt p)
   (a:=mix p y 1) (b:=mix p 1 y) (D:=d)
   (by rw [Real.sq_sqrt hp]; exact hm _ _) (by rw [Real.sq_sqrt hp]; exact hm _ _) rfl
 rw [Real.sq_sqrt hp,hz,prodS] at hx
 change s*(1-y)^2*N≤ Q*d
 clear_value d
 let F (x:ℝ):=x*((1+y)*Q+x/2)
 have hf:F (s*(1-y)^2*N)*(2*y*Q^2+F (s*(1-y)^2*N)) ≤
     F (Q*d)*(2*y*Q^2+F (Q*d)):=by
   unfold rootTest at h
   dsimp only [F] at h ⊢
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) s*(1-y)^2*h - Q^4*hx
 by_contra! hg
 have hj:F (Q*d) < F (s*(1-y)^2*N):=by
   refine (mul_lt_mul_of_pos_right hg (show 0 < (1+y)*Q+Q*d/2 by positivity)).trans_le ?_
   exact mul_le_mul_of_nonneg_left (by linarith only [hg]) (by positivity)
 have hn':0≤ F (Q*d):=by unfold F;positivity
 apply (not_lt.mpr hf)
 have hp'':0 < F (s*(1-y)^2*N):=hn'.trans_lt hj
 exact (mul_le_mul_of_nonneg_right hj.le (show 0≤2*y*Q^2+F (Q*d) by positivity)).trans_lt
   (mul_lt_mul_of_pos_left (by linarith only [hj]) hp'')
end HalfOrder.OrderStep
namespace HalfOrder.OrderStep
def resA (s x V H G:ℝ):=V-x^2*H-s*x*G
def resB (s x V G:ℝ):=V+s*x*G
def flux (s x V H G C D k l r y t:ℝ) :=
 let L:=V*k-resA s x V H G*l
 let R:=V*k-resB s x V G*r
 x^2*H*y-s*x*G*(1-y)+
 (s*x*(G-C)*(1-y^2)+s*x^2*D-x^2*H*y^2+s*(L*y^2+R))*t+
 s*(3*V*k*(prodS s)^2*(1-y^2)^2*(1+y^2)-L*y^6-R)*t^5
set_option maxHeartbeats 1800000 in
abbrev fluxApply {s x V H G C D k l u r t p:ℝ}
   (hp:0≤ p) (hp':p≤1)
   (hs:0≤ s) (hz:p*(1-p)=(prodS s)^2) (hv:0 < V)
   (hr:0≤ r) (hrt:r≤ t) (_ht':t≤1)
   (h:∀ y:ℝ, 0≤ y→ y≤1→ ∃ N Q:ℝ, 0≤ N∧0 < Q ∧
     0≤ rootTest s y N Q∧0≤ V*s*N*(1-y)^2+Q*flux s x V H G C D k l u y t) :
   resA s x V H G*hc6 s l r+(resB s x V G*hc6 s u t-s*(x^2*D)*t^2)+s*(x*C)*(t^2-r^2) ≤
   V*(hc6 s k (mix p r t)+hc6 s k (mix p t r)):=by
 have ht:=hr.trans hrt
 obtain ⟨y,hy,hy',rfl⟩:∃ y:ℝ,0≤ y∧y≤1∧r=y*t:=by
   rcases ht.eq_or_lt with h|h
   · exact ⟨0,le_rfl,zero_le_one,by grind_linarith -abstractProof⟩
   exact ⟨r/t,by positivity,(div_le_one h).mpr hrt,(div_mul_cancel₀ r h.ne').symm⟩
 obtain ⟨N,Q,hn,hq,he,ha⟩:=h y hy hy'
 have hh:0≤ V*(mix p y 1+mix p 1 y-y-1)+flux s x V H G C D k l u y t:=by
   apply nonneg_of_mul_nonneg_right _ hq
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) ha+V*rootBound hp hp' hs hz hy hn hq he
 obtain ⟨h₂,h₆⟩:=mix6 (y:=y) hp hp'
 rw [hz] at h₆
 rw [(mix_scale p y ht).1,(mix_scale p y ht).2]
 unfold flux at hh
 dsimp only at hh
 unfold hc6
 unfold resA resB at hh ⊢
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) t*hh+V*(1-s*k)*t^2*h₂ + V*s*k*t^6*h₆

def innerRay (s u:ℝ):=s*(1-u)
def outerRay (s u:ℝ):=innerRay s u+u
private abbrev toRay {y s:ℝ} (hs:0 < s) (hy:0≤ y) (hy':y≤1) :
   ∃ u:ℝ, 0≤ u∧u≤1∧0 < outerRay s u∧innerRay s u= y*outerRay s u:=by
 have h:=sub_nonneg.mpr hy'
 have h1:0 < y+s*(1-y):=by
   rcases hy.eq_or_lt with h0|h0
   · rw [← h0];simpa using hs
   positivity
 refine ⟨s*(1-y)/(y+s*(1-y)),by positivity,(div_le_one h1).mpr (by grind_linarith -abstractProof),?_,?_⟩
 · unfold outerRay innerRay
   field_simp
   linarith only [hs]
 unfold outerRay innerRay
 field_simp
 (clear * -;grobner -abstractProof)
end HalfOrder.OrderStep
namespace HalfOrder.OrderStep
def midL (Z:ℝ):=1-Z/2-14/100*Z^2
def midT (s Z k P:ℝ):=3+2*s*P-s*k*(6*Z-3*Z^2)-2*midL Z
def andTest (s h Z k P:ℝ):=2*h+s*k*(6*Z-9*Z^2)-2*s*P
def orTest (s Z k P:ℝ):=(midT s Z k P)^2-1-2*Z
private lemma midL_le {Z:ℝ} (h:0≤ Z) (h':Z≤1/10) :
   midL Z≤ Real.sqrt (1-Z):=by
 apply Real.le_sqrt_of_sq_le
 have hq:0≤3/100-14/100*Z-(14/100)^2*Z^2:=by nlinarith
 unfold midL
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) Z^2*hq
private abbrev midT_le {Z T p:ℝ} (hp:0≤ p) (hp':p≤1)
   (hz:p*(1-p)=Z) (hb:0≤4*Z*(2+Z)-(T^2-1-2*Z)^2) :
   T≤ Real.sqrt (1-p^2)+Real.sqrt (1-(1-p)^2):=by
 have h:=Real.sq_sqrt (show 0≤1-p^2 by nlinarith)
 have h':=Real.sq_sqrt (show 0≤1-(1-p)^2 by nlinarith)
 let a:=Real.sqrt (1-p^2)
 let b:=Real.sqrt (1-(1-p)^2)
 have ha:0≤ a:=Real.sqrt_nonneg _
 have h₁:0≤ b:=Real.sqrt_nonneg _
 have he:(a*b)^2=Z*(2+Z):=by rw [mul_pow,h,h',← hz];(clear * -;grobner -abstractProof)
 have he':a^2+b^2=1+2*Z:=by rw [h,h',← hz];(clear * -;grobner -abstractProof)
 have h2:T^2-1-2*Z≤2*(a*b):=by
   apply le_of_sq_le_sq _ (by positivity)
   linarith only [he,hb]
 apply le_of_sq_le_sq _ (show 0≤ a+b by positivity)
 linarith only [h2,he']
private lemma midEval (s k:ℝ) {q:ℝ} (hq:0≤ q) :
   hc6 s k (Real.sqrt q)= Real.sqrt q-q+s*k*(q-q^3):=by
 unfold hc6
 rw [show (Real.sqrt q)^6=((Real.sqrt q)^2)^3 by (clear * -;grobner -abstractProof),Real.sq_sqrt hq]
set_option maxHeartbeats 1400000 in
abbrev midBase {p s:ℝ} {P K:ℝ→ ℝ} (hp:0≤ p) (hp':p≤1/10)
   (he:Real.sqrt p+Real.sqrt (1-p)-1=s)
   (hz:p*(1-p)=(prodS s)^2) (hh:Real.sqrt (p*(1-p))=prodS s)
   (hp0:P 0=1) (hk:K 0=0) (hl:P (-1)=0) (hr:P 1=0)
   (ha:0≤ andTest s (prodS s) ((prodS s)^2) (K (-1/2)) (P (-1/2)))
   (hb:let Z:=(prodS s)^2;
         0≤4*Z*(2+Z)-(orTest s Z (K (1/2)) (P (1/2)))^2) :
   SmallTests p s P (fun m=>hc6 s (K m)):=by
 have hq:0≤1-p:=by grind_linarith -abstractProof
 have hzz:p*(1-p)≤1/10:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 dsimp only [SmallTests]
 refine ⟨?_,?_,?_,?_,?_⟩
 · norm_num [hl,hc6]
 · norm_num [hr,hc6]
 · rw [hp0,hk,midEval _ _ hp,midEval _ _ hq]
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [he]
 · rw [midEval _ _ (sq_nonneg _),midEval _ _ (mul_nonneg hp hq),midEval _ _ (sq_nonneg _),
     Real.sqrt_sq hp,Real.sqrt_sq hq,hh]
   unfold andTest at ha
   rw [← hz] at ha
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [ha]
 · rw [midEval _ _ (show 0≤1-p^2 by nlinarith («discharger»:=by clear * -;grobner -abstractProof)),
     midEval _ _ (show 0≤1-p*(1-p) by grind_linarith -abstractProof),midEval _ _ (show 0≤1-(1-p)^2 by nlinarith («discharger»:=by clear * -;grobner -abstractProof))]
   have h₂:=midL_le (mul_nonneg hp hq) hzz
   have h₃:=midT_le (T:=midT s ((prodS s)^2) (K (1/2)) (P (1/2)))
     hp (by grind_linarith -abstractProof) hz hb
   rw [← hz] at h₃
   unfold midT at h₃
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [h₂,h₃]
end HalfOrder.OrderStep
namespace HalfOrder.OrderStep.Middle
open Packed.Four Set
lemma coord {v:ℝ} (h:v ∈ Icc (-1:ℝ) 1) :
   ∃ a ∈ Icc (0:ℝ) 1, 2*a-1=v:=⟨(v+1)/2,⟨by linarith [h.1],by linarith [h.2]⟩,by (clear * -;grobner -abstractProof)⟩
set_option maxHeartbeats 1500000 in
abbrev init_ok (hi:Init) {v:ℝ} (hv:v ∈ Icc (-1:ℝ) 1) :
   let s:=sig v
   let Z:=(prodS s)^2
   0≤ andTest s (prodS s) Z (kap v (-1/2)) (price v (-1/2)) ∧
   0≤4*Z*(2+Z)-(orTest s Z (kap v (1/2)) (price v (1/2)))^2 ∧
   ∀ y:ℝ, 0≤ y→ y≤1 →
     0≤ pol y 1 s tabN∧0 < pol y 1 s tabQ ∧
     0≤ rootTest s y (pol y 1 s tabN) (pol y 1 s tabQ):=by
 obtain ⟨a,ha,rfl⟩:=coord hv
 have h:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
 obtain ⟨h1,h2,h3,h4,h5⟩:=hi
 dsimp only
 refine ⟨?_,?_,?_⟩
 · have hh:=PP.checked h h ha h h1
   simp only [andP,ps,st,ek,eprice,esig,ea,es,em,ep,vv,hneg,eC,er,en 1,en 2,en 6,en 9] at hh
   norm_num [andTest,prodS,div_eq_mul_inv] at hh ⊢
   exact hh
 · have hh:=PP.checked h h ha h h2
   simp only [orP,ps,st,ek,eprice,esig,ea,es,em,ep,vv,hpos,eC,er,en 1,en 2,en 3,en 4,en 6] at hh
   norm_num [orTest,midT,midL,prodS,div_eq_mul_inv] at hh ⊢
   exact hh
 intro y hy hy'
 have hY:y ∈ Icc (0:ℝ) 1:=⟨hy,hy'⟩
 have ha1:=PP.checked h h ha hY h3
 have ha2:=PP.checked h h ha hY h4
 have ha3:=PP.checked h h ha hY h5
 simp only [rootP,calc_eval,st,esig,ea,es,em,ep,vv,eC,eD,er,en 1,en 2] at ha1 ha2 ha3
 norm_num [rootTest,div_eq_mul_inv] at ha1 ha2 ha3 ⊢
 exact ⟨ha1,by linarith («discharger»:=by clear * -;grobner -abstractProof) only [ha2],ha3⟩
end HalfOrder.OrderStep.Middle
namespace HalfOrder.OrderStep.Middle
open Packed.Four Set
def ray (s x V H G C D k l r u t:ℝ) :=
 let E:=outerRay s u
 let y:=innerRay s u
 let q:=E^2-y^2
 let N:=pol y E s tabN
 let Q:=pol y E s tabQ
 let L:=V*k-resA s x V H G*l
 let R:=V*k-resB s x V G*r
 (V*s*N*(E-y)^2+Q*(x^2*H*y*E-s*x*G*(E-y)*E))*E^4+
 Q*((s*x*(G-C)*q+s*x^2*D*E^2-x^2*H*y^2+s*(L*y^2+R*E^2))*E^4)*t+
 Q*s*(3*V*k*(prodS s)^2*q^2*(E^2+y^2)-L*y^6-R*E^6)*t^5
def mainSlack (v m x u t:ℝ) :=
 let f:=pol m (4*x-1) v
 ray (sig v) x (f tabV) (f tabH) (f tabG) (f tabC) (f tabD)
   (kap v m) (kap v (m-x)) (kap v (m+x)) u t

private abbrev scale (b s y:ℝ) {l:Tab}
   (h:∀ e ∈ l,e.2.1+e.2.2.1=3) :
   pol (y*b) b s l=pol y 1 s l*b^3:=by
 induction l with
 | nil=>simp [pol]
 | cons e l ih=>
   rcases e with ⟨z,i,j,k⟩
   have he:i+j=3:=h _ List.mem_cons_self
   simp only [pol]
   rw [ih (by intro a ha; exact h a (List.mem_cons_of_mem _ ha)),add_mul]
   congr 1
   rw [← he,mul_pow,pow_add,one_pow]
   (clear * -;grobner -abstractProof)
set_option maxHeartbeats 3000000 in
lemma ray_ok {s x V H G C D k l r u t y:ℝ}
   (h:0≤ ray s x V H G C D k l r u t)
   (he:0 < outerRay s u) (hy:innerRay s u=y*outerRay s u) :
   0≤ V*s*pol y 1 s tabN*(1-y)^2+pol y 1 s tabQ*flux s x V H G C D k l r y t:=by
 unfold ray at h
 dsimp only at h
 rw [hy,scale _ _ _ (l:=tabN) (by decide),scale _ _ _ (l:=tabQ) (by decide)] at h
 apply nonneg_of_mul_nonneg_right _ (pow_pos he 9)
 unfold flux
 dsimp only
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h
variable {a b c d:ℝ}
lemma ex (j:ℕ):(xp j).atR a b c d= fx j b d:=by
 unfold fx xp
 split_ifs<;>simp only [em,ea,eB,eD,en 1,er]<;>norm_num [div_eq_mul_inv]
lemma emx (j:ℕ):(mp j).atR a b c d= fm j a (fx j b d):=by
 unfold fm mp
 split_ifs<;>simp only [em,es,eA,en 1,en 2,en 3,ex,er]<;>norm_num
lemma eu (j:ℕ):(up j).atR a b c d= fu j b d:=by
 unfold up fu
 split_ifs<;>rfl
set_option maxHeartbeats 1800000 in
lemma chart_valid {j:ℕ} {t:ℝ} (h:Cover (angleCheck j) Cell.root)
   (ha:a ∈ Icc (0:ℝ) 1) (hb:b ∈ Icc (0:ℝ) 1) (hc:c ∈ Icc (0:ℝ) 1)
   (hd:d ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) :
   0≤ mainSlack (2*c-1) (fm j a (fx j b d)) (fx j b d) (fu j b d) t:=by
 have hv:=triValid (j:=j) (p:=angleP vv (mp j) (xp j) (up j)) ha hb hc hd ht h
 simp only [angleP,calc_eval,esig,ek,ea,es,em,ep,vv,emx,ex,eu,eC,er,en 1,en 2,en 3,en 4] at hv
 norm_num [mainSlack,ray,resA,resB,innerRay,outerRay,prodS,div_eq_mul_inv] at hv ⊢
 exact hv
private abbrev chart_pick {m x:ℝ} (_hx:0≤ x)
   (h1:|m|+x≤1) (h2:3*x+|m|≤3/2) :
   ∃ (c:ℝ), c ∈ Icc (0:ℝ) 1 ∧
     ((x≤1/4∧m=(2*c-1)*(1-x))∨(1/4≤ x∧x≤1/2∧m=(2*c-1)*(3/2-3*x))):=by
 have hp {a:ℝ} (ha:|m|≤ a) :
     ∃ c ∈ Icc (0:ℝ) 1, m=(2*c-1)*a:=by
   rcases (le_trans (abs_nonneg m) ha).eq_or_lt with h|h
   · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [abs_le.mp ha]⟩
   refine ⟨(m+a)/(2*a), ⟨div_nonneg (by linarith [abs_le.mp ha]) (by positivity),
     (div_le_one (by positivity)).mpr (by linarith [abs_le.mp ha])⟩,?_⟩
   field_simp;(clear * -;grobner -abstractProof)
 rcases le_total x (1/4) with h|h
 · obtain ⟨c,hc,he⟩:=hp (a:=1-x) (by grind_linarith -abstractProof)
   exact ⟨c,hc,.inl ⟨h,he⟩⟩
 · obtain ⟨c,hc,he⟩:=hp (a:=3/2-3*x) (by grind_linarith -abstractProof)
   exact ⟨c,hc,.inr ⟨h,by linarith [abs_nonneg m],he⟩⟩

private lemma chart_ratio {a b:ℝ} (ha:0≤ a) (h:a≤ b) :
   ∃ r ∈ Icc (0:ℝ) 1, a=b*r:=by
 rcases (ha.trans h).eq_or_lt with hb|hb
 · exact ⟨0,⟨le_rfl,zero_le_one⟩,by grind_linarith -abstractProof⟩
 exact ⟨a/b,⟨by positivity,(div_le_one hb).mpr h⟩,by field_simp⟩

abbrev angle_valid {m x v u t:ℝ} (h:∀ j:ℕ, j≤2→ Cover (angleCheck j) Cell.root)
   (hx:0≤ x) (h1:|m|+x≤1) (h2:3*x+|m|≤3/2)
   (hv:v ∈ Icc (-1:ℝ) 1) (hu:u ∈ Icc (0:ℝ) 1) (ht:t ∈ Icc (0:ℝ) 1) :
   0≤ mainSlack v m x u t:=by
 have hv':(v+1)/2 ∈ Icc (0:ℝ) 1:=⟨by linarith [hv.1],by linarith [hv.2]⟩
 have hv'':2*((v+1)/2)-1=v:=by (clear * -;grobner -abstractProof)
 obtain ⟨c,hc,hc'⟩:=chart_pick hx h1 h2
 rcases hc' with ⟨h₁,he⟩|⟨h₁,h₂,he⟩
 · have hq:4*x ∈ Icc (0:ℝ) 1:=⟨by positivity,by grind_linarith -abstractProof⟩
   rcases le_total u (4*x) with h₀|h₀
   · obtain ⟨r,hr,hu'⟩:=chart_ratio hu.1 h₀
     have H:=chart_valid (h 0 (by decide)) hc hq hv' hr ht
     norm_num [fx,fm,fu,hv''] at H
     rw [hu',he]
     convert H using 2
   · obtain ⟨q,hq',hu'⟩:=chart_ratio hq.1 h₀
     have H:=chart_valid (h 1 (by decide)) hc hq' hv' hu ht
     norm_num [fx,fm,fu,hv''] at H
     rw [he]
     rw [show q*u/4=x by grind_linarith -abstractProof] at H
     exact H
 · have hq:4*x-1 ∈ Icc (0:ℝ) 1:=⟨by grind_linarith -abstractProof,by grind_linarith -abstractProof⟩
   have H:=chart_valid (h 2 (by decide)) hc hq hv' hu ht
   norm_num [fx,fm,fu,hv''] at H
   rw [he]
   convert H using 2
end HalfOrder.OrderStep.Middle
namespace HalfOrder.OrderStep.Middle
open Packed.Four Set
def recSlack (v m x:ℝ) :=
 let f:=pol m (4*x-1) v
 let V:=f tabV
 let G:=f tabG
 let A:=resA (sig v) x V (f tabH) G
 let B:=resB (sig v) x V G
 0≤ V-1/10∧0≤ A∧0≤ B∧0≤ A*price v (m-x)+B*price v (m+x)+
   x^2*(2*f tabC-(1+m+x)*f tabD)-2*V*price v m
set_option maxHeartbeats 1500000 in
abbrev r_valid {m x v:ℝ} (h:∀ j:ℕ,j=0∨j=2→ Stable j)
   (hx:0≤ x) (h1:|m|+x≤1) (h2:3*x+|m|≤3/2)
   (hv:v ∈ Icc (-1:ℝ) 1):recSlack v m x:=by
 have h₁ (mode:ℕ) (hn:mode=0∨mode=2) (c q:ℝ)
     (hc:c ∈ Icc (0:ℝ) 1) (hq:q ∈ Icc (0:ℝ) 1):
     recSlack v (fm mode c (fx mode q 0)) (fx mode q 0):=by
   obtain ⟨a,ha,he⟩:=coord hv
   have z:(0:ℝ) ∈ Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
   obtain ⟨e,f,g,i⟩:=h mode hn
   have hh:=And.intro (PP.checked hc hq ha z e) (And.intro (PP.checked hc hq ha z f)
     (And.intro (PP.checked hc hq ha z g) (PP.checked hc hq ha z i)))
   simp only [guards,st,calc_eval,eprice,esig,ea,es,em,ep,vv,emx,ex,eC,er,en 1,en 2,en 4] at hh
   norm_num [recSlack,resA,resB,he] at hh ⊢
   exact hh
 obtain ⟨c,hc,hc'⟩:=chart_pick hx h1 h2
 rcases hc' with ⟨ha,he⟩|⟨ha,hb,he⟩
 · have H:=h₁ 0 (by decide) c (4*x) hc ⟨by positivity,by grind_linarith -abstractProof⟩
   norm_num [fx,fm] at H
   rw [he]
   convert H using 1
 · have H:=h₁ 2 (by decide) c (4*x-1) hc ⟨by grind_linarith -abstractProof,by grind_linarith -abstractProof⟩
   norm_num [fx,fm] at H
   rw [he]
   convert H using 1
set_option maxHeartbeats 1500000 in
abbrev mid_propagate (h:Test) {v p:ℝ} (hv:v ∈ Icc (-1:ℝ) 1)
   (hp:0≤ p) (hp':p≤1) (hz:p*(1-p)=(prodS (sig v))^2) :
   Propagate p (sig v) (price v) (fun m=>hc6 (sig v) (kap v m)):=by
 intro m x hx h1 h2
 let s:=sig v
 let f:=pol m (4*x-1) v
 let V:=f tabV
 let H:=f tabH
 let G:=f tabG
 let C:=f tabC
 let D:=f tabD
 let A:=resA s x V H G
 let B:=resB s x V G
 have hs:0 < s:=by unfold s sig;linarith («discharger»:=by clear * -;grobner -abstractProof) only [hv.1]
 obtain ⟨hV,hA,hB,hP⟩:=r_valid h.2.1 hx h1 h2 hv
 have hV':0 < V:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [show 0≤ V-1/10 from hV]
 refine ⟨V,A,B,x*C,x^2*D,hV',hA,hB,?_,?_⟩
 · change 0≤ A*price v (m-x)+B*price v (m+x)+x^2*(2*C-(1+m+x)*D)-2*V*price v m at hP
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hP]
 intro r t hr hrt ht
 apply fluxApply (H:=H) (G:=G) (x:=x) (C:=C) (D:=D) (k:=kap v m) (l:=kap v (m-x))
   (u:=kap v (m+x)) hp hp' hs.le hz hV' hr hrt ht
 intro y hy hy'
 obtain ⟨u,hu,hu',he,hey⟩:=toRay hs hy hy'
 obtain ⟨hn,hq,htest⟩:=(init_ok h.1 hv).2.2 y hy hy'
 have hsl:=angle_valid (u:=u) (t:=t) h.2.2 hx h1 h2 hv ⟨hu,hu'⟩ ⟨hr.trans hrt,ht⟩
 unfold mainSlack at hsl
 dsimp only at hsl
 exact ⟨_,_,hn,hq,htest,ray_ok hsl he hey⟩
end HalfOrder.OrderStep.Middle
namespace HalfOrder.OrderStep.Middle
open Packed.Four Set OMA.S_arxiv_2410_10147
set_option maxHeartbeats 1500000 in
abbrev middle_order (h:Test) {n:ℕ} (ρ z w:ℝ) (hρ:0≤ ρ) (hρ':ρ≤1)
   (hd:(1-ρ)/2=z^2) (hz:1/10≤ z) (hz':10*z≤3) (hw:0≤ w) (hw':w^2=1-z^2)
   (g:Cube n→ Bool) (hg:Ordered g) (hb:bias g=0) :
   z+w-1≤2*surplus ρ g:=by
 have h1:1094/1000-z≤ w:=by
   apply le_of_sq_le_sq _ hw
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hw',mul_nonneg (show 0≤ z-1/10 by grind_linarith -abstractProof) (show 0≤3/10-z by grind_linarith -abstractProof),hz]
 have h2:w≤1254/1000-z:=by
   apply le_of_sq_le_sq _ (by grind_linarith -abstractProof)
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hw',sq_nonneg (z-3/10),hz']
 let v:=((z+w-1)*1000-174)/80
 have hv:v ∈ Icc (-1:ℝ) 1:=by unfold v;constructor<;>linarith («discharger»:=by clear * -;grobner -abstractProof) only [h1,h2]
 have he:sig v=z+w-1:=by unfold sig v;(clear * -;grobner -abstractProof)
 have hs:0≤ sig v:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [he,h1]
 have h0:0≤ z:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [hz]
 have hp:z^2≤1/10:=by
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg (show 0≤3/10-z by linarith («discharger»:=by clear * -;grobner -abstractProof) only [hz']) (show 0≤3/10+z by positivity)]
 have hw1:Real.sqrt (1-z^2)=w:=by rw [← hw',Real.sqrt_sq hw]
 have ht:prodS (sig v)=z*w:=by rw [prodS,he];linarith («discharger»:=by clear * -;grobner -abstractProof) only [hw']
 have hz1:z^2*(1-z^2)=(prodS (sig v))^2:=by rw [ht,mul_pow,hw']
 have hh:Real.sqrt (z^2*(1-z^2))=prodS (sig v):=by
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h0,hw1,ht]
 have hk:kap v 0=0:=by simp [kap]
 have ep:price v 0=1:=by simp [price]
 have ha:=init_ok h.1 hv
 have hs1:=mid_propagate h hv (sq_nonneg z) (by linarith («discharger»:=by clear * -;grobner -abstractProof) only [hp]) hz1
 have hs2:=midBase (s:=sig v) (P:=price v) (K:=kap v) (sq_nonneg z) hp
   (by rw [Real.sqrt_sq h0,hw1,he]) hz1 hh ep hk (by norm_num [price]) (by norm_num [price]) ha.1 ha.2.1
 rw [← hd] at hs1 hs2
 have hl:=small_rec hρ hρ' hs hs1 (small_start hs2) g hg.1
 change sig v*price v (bias g)≤2*moment ρ (hc6 (sig v) (kap v (bias g))) g at hl
 rw [hb,hk,ep,mul_one] at hl
 have e:moment ρ (hc6 (sig v) 0) g=surplus ρ g:=by
   have e':(fun x => hc6 (sig v) 0 (Real.sqrt (noise ρ g x)))=
       fun x => Real.sqrt (noise ρ g x)-noise ρ g x:=by
     funext x
     simp [hc6,Real.sq_sqrt (noise_nonneg hρ hρ' g x)]
   rw [moment,e',avg_sub,mean_post]
   rfl
 rw [e,he] at hl
 exact hl
end HalfOrder.OrderStep.Middle
namespace HalfOrder
namespace Packed
abbrev SExpr:=Four.PP
abbrev X:=Four.PP.A
abbrev Y:=Four.PP.B
abbrev Z:=Four.PP.C
def Four.PP.ev (x y z:ℝ) (f:SExpr):=f.atR x y z 0
lemma evalPlus (x y z:ℝ) (f g:SExpr):
   (f+g).ev x y z= f.ev x y z+g.ev x y z:=rfl
lemma evalMinus (x y z:ℝ) (f g:SExpr):
   (f-g).ev x y z= f.ev x y z - g.ev x y z:=rfl
lemma evalTimes (x y z:ℝ) (f g:SExpr):
   (f*g).ev x y z= f.ev x y z*g.ev x y z:=rfl
lemma evalPower (x y z:ℝ) (f:SExpr) (n:ℕ):
   (f^n).ev x y z= f.ev x y z ^ n:=rfl
lemma evalNat (x y z:ℝ) (n:ℕ):
   (ofNat(n):SExpr).ev x y z=(n:ℝ):=rfl
def lift3 (f:SExpr) (a b c:ℕ):=f+0*(X^(a-1)*Y^(b-1)*Z^(c-1))
def Four.PP.closedTest (k _i _j _l a b c:ℕ) (f:SExpr):=
 (lift3 f a b c).check k Four.Cell.root
lemma closedOk {f:SExpr} {k i j l A B C:ℕ} (h:f.closedTest k i j l A B C= true)
   {x y z:ℝ} (hx:0≤ x) (hx':x≤1) (hy:0≤ y) (hy':y≤1)
   (hz:0≤ z) (hz':z≤1):0≤ f.ev x y z:=by
 have hv:0≤(lift3 f A B C).ev x y z:=
   Four.PP.checked ⟨hx,hx'⟩ ⟨hy,hy'⟩ ⟨hz,hz'⟩ ⟨le_rfl,zero_le_one⟩ (Four.Cover.leaf (k:=k) h)
 simpa only [lift3,evalPlus,evalTimes,evalNat,Nat.cast_zero,zero_mul,add_zero] using hv
def nj6 (neg:Bool) (D y:SExpr):=
 y*(1-y)*(if neg then 10*(40-D)^2-14*D*((40+D)*y-D) else
   10*(40-D)^2+19*D*((40+D)*y-D))
def nt6 (D a b:SExpr):=
 (1280000*a*b+(6640-6*D^2)*D*(b^2-a^2))*(256000+D*(40-D)^2)
def ng6 (neg:Bool) (D a b:SExpr):=
 (a+b)*(if neg then 6400*(40-D)^3-28*D*(960*(a*b-40*D)+5*D*(b^2-a^2)) else
   6400*(40-D)^3+36480*D*(a*b-40*D))
def np6 (neg:Bool) (D y v:SExpr):=
 let a:=D+(40-D)*y
 let b:=D+(40-D)*v
 let J:=(1296+28*D+32*D^2)*nj6 neg D y+(304+120*D+26*D^2)*nj6 neg D v
 let T:=nt6 D a b
 let G:=ng6 neg D a b
 let F:=3*(y+v)-2*(y^2+v^2+y*v)
 G*(64000000*T*J+10240000000000*D^2*(40+D)^2*(v-y)^2*G)-
   (1650-39*D)^2*(80-D)^2*T^2*F^2
set_option maxHeartbeats 2200000 in
lemma np6_checks:
   (np6 false (4*Z) (X*Y) Y).closedTest 290 0 19 0 9 28 21 &&
   (np6 true (4*Z) (X*Y) Y).closedTest 290 0 28 0 9 37 21:=by decide +kernel
end Packed
end HalfOrder
namespace HalfOrder
open Packed
def nj (d τ y:ℝ):=
 y*(1-y)*((1-d)^2+2*d*τ*((1+d)*y-d))
def nc (d:ℝ):=83/200-3/5*d^2
def nt (d A B:ℝ):=
 (2*A*B+nc d*d*(B^2-A^2))*(1+d*(1-d)^2/4)
def nu (neg:Bool):ℝ:=if neg then -(7/10) else 19/20
def nr (neg:Bool) (d A B:ℝ):=
 (1-d)^3+d*nu neg*(6*(A*B-d)+(if neg then 5/4*d*(B^2-A^2) else 0))
def ng (neg:Bool) (d A B:ℝ):=(A+B)*nr neg d A B
def nf (y v:ℝ):=3*(y+v)-2*(y^2+v^2+y*v)
def nEta (d:ℝ):=81/100+7/10*d+32*d^2
def nR (d:ℝ):=19/100+3*d+26*d^2
def nMax (d:ℝ):=33/80-39/100*d
lemma nj6ev {d y x z t:ℝ} {D r:SExpr} (hD:D.ev x z t=40*d)
   (hr:r.ev x z t=y) (i:Bool):
   (nj6 i D r).ev x z t=16000*nj d (nu i) y:=by
 cases i<;>simp [nj6,evalTimes,evalMinus,evalPlus,evalPower,evalNat,hD,hr,nj,nu]<;>(clear * -;grobner -abstractProof)
abbrev nt6ev {d A B x z t:ℝ} {D a b:SExpr} (hD:D.ev x z t=40*d)
   (ha:a.ev x z t=40*A) (hb:b.ev x z t=40*B):
   (nt6 D a b).ev x z t=262144000000000*nt d A B:=by
 have h₁:1280000*(40*A)*(40*B)+(6640-6*(40*d)^2)*(40*d)*((40*B)^2-(40*A)^2)=
     1024000000*(2*A*B+nc d*d*(B^2-A^2)):=by
   rw [show 6640-6*(40*d)^2=16000*nc d by unfold nc;(clear * -;grobner -abstractProof)]
   (clear * -;grobner -abstractProof)
 have h₂:256000+40*d*(40-40*d)^2=256000*(1+d*(1-d)^2/4):=by (clear * -;grobner -abstractProof)
 simp only [nt6,evalTimes,evalMinus,evalPlus,evalPower,evalNat,hD,ha,hb]
 push_cast
 rw [h₁,h₂,nt]
 exact (mul_mul_mul_comm _ _ _ _).trans (by norm_num)
lemma ng6ev {d A B x z t:ℝ} {D a b:SExpr} (hD:D.ev x z t=40*d)
   (ha:a.ev x z t=40*A) (hb:b.ev x z t=40*B) (i:Bool):
   (ng6 i D a b).ev x z t=16384000000*ng i d A B:=by
 cases i<;>simp [ng6,evalTimes,evalMinus,evalPlus,evalPower,evalNat,hD,ha,hb,ng,nr,nu]<;>(clear * -;grobner -abstractProof)
abbrev np6_pos (i:Bool) {y v d A B:ℝ}
   (hy:0≤ y) (hy':y≤ v) (hv:0≤ v) (hv':v≤1)
   (hd:0≤ d) (hd':40*d≤4) (ha:A=d+(1-d)*y) (hb:B=d+(1-d)*v):
   let T:=nt d A B
   let G:=ng i d A B
   let J:=nEta d*nj d (nu i) y+nR d*nj d (nu i) v
   nMax d^2*(1-d/2)^2*T^2*nf y v^2≤ G*(T*J+d^2*(1+d)^2*(v-y)^2*G):=by
 intro T G J
 obtain ⟨u,hu,hu',he⟩:∃ u:ℝ,0≤ u∧u≤1∧u*v=y:=by
   rcases hv.eq_or_lt with h|h
   · exact ⟨0,le_rfl,zero_le_one,by grind_linarith -abstractProof⟩
   exact ⟨y/v,by positivity,(div_le_one h).mpr hy',div_mul_cancel₀ _ h.ne'⟩
 let t:=40*d/4
 let Z':=4*Z
 have h:0≤(np6 i Z' (X*Y) Y).ev u v t:=by
   obtain ⟨hl,hr⟩:=Bool.and_eq_true _ _ |>.mp np6_checks
   have ht:0≤ t:=by unfold t; positivity
   have ht':t≤1:=by unfold t;grind_linarith -abstractProof
   cases i
   · exact closedOk hl hu hu' hv hv' ht ht'
   · exact closedOk hr hu hu' hv hv' ht ht'
 have hD:Z'.ev u v t=40*d:=by
   change (↑(4:ℕ):ℝ)*t=_
   unfold t;norm_num;(clear * -;grobner -abstractProof)
 have hx:(X*Y).ev u v t=y:=he
 have hy1:Y.ev u v t=v:=rfl
 have hA:(Z'+(40-Z')*(X*Y)).ev u v t=40*A:=by
   rw [evalPlus,hD,evalTimes,evalMinus,hx,hD,ha,evalNat];norm_num;(clear * -;grobner -abstractProof)
 have hB:(Z'+(40-Z')*Y).ev u v t=40*B:=by
   rw [evalPlus,hD,evalTimes,evalMinus,hy1,hD,hb,evalNat];norm_num;(clear * -;grobner -abstractProof)
 unfold np6 at h
 dsimp only at h
 simp only [evalMinus,evalTimes,evalPlus,evalPower,evalNat,nj6ev hD hx,nj6ev hD hy1,
   nt6ev hD hA hB,ng6ev hD hA hB,hD,hx,hy1] at h
 norm_num at h
 have hm:1650-39*(40*d)=4000*nMax d:=by unfold nMax;(clear * -;grobner -abstractProof)
 have ht:80-40*d=80*(1-d/2):=by (clear * -;grobner -abstractProof)
 have hp:40+40*d=40*(1+d):=by (clear * -;grobner -abstractProof)
 have hj:1296+28*(40*d)+32*(40*d)^2=1600*nEta d:=by unfold nEta;(clear * -;grobner -abstractProof)
 have hr:304+120*(40*d)+26*(40*d)^2=1600*nR d:=by unfold nR;(clear * -;grobner -abstractProof)
 unfold T G J nf
 rw [hm,ht,hp,hj,hr] at h
 linear_combination (1/(16384000000*64000000*262144000000000*16000*1600))*h
lemma nc_bound {d:ℝ} (hd:0≤ d) (hd':40*d≤4):
   0≤ nc d∧nc d≤5/12∧0≤1-d^2-nc d^2∧
   (1-d^2-nc d^2)*(1-d^2)≤2*nc d:=by
 have h:d^2≤51/1000:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hl:0≤ nc d:=by unfold nc;grind_linarith -abstractProof
 have hu:nc d≤5/12:=by unfold nc; nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 refine ⟨hl,hu,by nlinarith («discharger»:=by clear * -;grobner -abstractProof),?_⟩
 have h4:=mul_le_mul_of_nonneg_right h (sq_nonneg d)
 have h6:=mul_le_mul_of_nonneg_right h (sq_nonneg (d^2))
 unfold nc
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [h4,h6,sq_nonneg d]
abbrev ng_prod {A B d D:ℝ} (hd:0 < d) (hd':40*d≤4)
   (hA:d≤ A) (hAB:A≤ B) (hB:B≤1)
   (hD:0≤ D)
   (he:D*(A+B+D/2)*(2*A*B+D*(A+B+D/2))= d^2*(1-d^2)*(B^2-A^2)^2):
   D*(A+B+D/2)≤ nc d*d*(B^2-A^2)∧
   d^2*(1-d^2)*(B-A)^2*(A+B)≤ D*nt d A B∧0 < nt d A B:=by
 have ha:=hd.trans_le hA
 have hb:=ha.trans_le hAB
 have hq:0≤1-d^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hF:0≤ B^2-A^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hG:0≤ B-A:=sub_nonneg.mpr hAB
 have h₁:d*B≤ A:=(mul_le_of_le_one_right hd.le hB).trans hA
 have h₂:d*(B^2-A^2)≤(1-d^2)*(A*B):=by
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (B+d*A)*h₁
 obtain ⟨hc,hc',h1,h2⟩:=nc_bound hd.le hd'
 have h3:(1-d^2-nc d^2)*(d*(B^2-A^2))≤2*nc d*(A*B):=by
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-d^2-nc d^2)*h₂ + A*B*h2
 have h4:D*(A+B+D/2)≤ nc d*d*(B^2-A^2):=by
   apply le_of_add_le_add_left (a:=A*B)
   apply le_of_sq_le_sq _ (by positivity)
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) he+d*(B^2-A^2)*h3
 have hw:0 < A+B:=by positivity
 have h5:D*(A+B)*(2*A*B)≤ d^2*(1-d^2)*(B-A)^2*(A+B)^2:=by
   rw [show d^2*(1-d^2)*(B-A)^2*(A+B)^2= d^2*(1-d^2)*(B^2-A^2)^2 by (clear * -;grobner -abstractProof),← he]
   exact mul_le_mul (mul_le_mul_of_nonneg_left (by grind_linarith -abstractProof) hD) (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
 have h8:D≤ d*(1-d)^2*(A+B)/2:=by
   apply le_of_mul_le_mul_right _ (show 0 < 2*A*B by positivity)
   have ht:D*(2*A*B)≤ d^2*(1-d^2)*(B-A)^2*(A+B):=by
     apply le_of_mul_le_mul_right _ hw
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h5
   have hj:d*(1-d^2)*(B-A)^2≤ A*B*(1-d)^2:=by
     have hj:d*(B-A)≤ A*B*(1-d):=by
       linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonneg_left hB (show 0≤ d*A by positivity),
         mul_le_mul_of_nonneg_right hA hb.le]
     have hq1:d*(1-d^2)*(B-A)≤ A*B*(1-d):=
       (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd.le (show 1-d^2≤1 by nlinarith («discharger»:=by clear * -;grobner -abstractProof))) hG).trans hj
     have hd1:0≤1-d:=by grind_linarith -abstractProof
     have hBA:B-A≤1-d:=by grind_linarith -abstractProof
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (B-A)*hq1+A*B*(1-d)*hBA
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) ht+d*(A+B)*hj
 refine ⟨h4,?_,by unfold nt; positivity⟩
 apply le_of_mul_le_mul_right _ hw
 rw [show d^2*(1-d^2)*(B-A)^2*(A+B)*(A+B)=d^2*(1-d^2)*(B^2-A^2)^2 by (clear * -;grobner -abstractProof),← he]
 have hz:=mul_le_mul (show A+B+D/2≤(1+d*(1-d)^2/4)*(A+B) by grind_linarith -abstractProof)
   (add_le_add_right h4 (2*A*B)) (by positivity) (by positivity)
 unfold nt
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) D*hz
lemma nj_pos {d y:ℝ} (hd:0≤ d) (hd':40*d≤4) (hy:0≤ y)
   (hy':y≤1) (i:Bool):0≤ nj d (nu i) y:=by
 unfold nj
 apply mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hy'))
 cases i<;>simp [nu]
 · nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hd,hd',mul_nonneg (show 0≤ d*(1+d) by positivity) hy]
 · nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hd,hd',mul_le_mul_of_nonneg_left hy' (show 0≤ d*(1+d) by positivity)]
abbrev nr_pos {d A B:ℝ} (hd:0≤ d) (hd':40*d≤4)
   (hA:d≤ A) (hAB:A≤ B) (hB:B≤1) (i:Bool):0≤ nr i d A B:=by
 have ha:=hd.trans hA
 have hb:=ha.trans hAB
 have h:0≤1-d:=by grind_linarith -abstractProof
 have h0:d^2≤ A*B:=by rw [sq]; exact mul_le_mul hA (hA.trans hAB) hd ha
 have h1:A*B≤1:=mul_le_one₀ (hAB.trans hB) hb hB
 cases i<;>simp [nr,nu]
 · have h2:0≤(1-d)^2-57/10*d^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg h h2,mul_le_mul_of_nonneg_left h0 hd]
 · have h2:(9/10:ℝ)^3≤(1-d)^3:=pow_le_pow_left₀ (by norm_num) (by grind_linarith -abstractProof) _
   have h3:6*(A*B-d)+5/4*d*(B^2-A^2)≤6:=by
     have h4:B^2-A^2≤1:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
     linarith («discharger»:=by clear * -;grobner -abstractProof) only [h1,hd,mul_le_mul_of_nonneg_left h4 hd]
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hd',h2,mul_le_mul_of_nonneg_left h3 hd]
abbrev ng_gain {d y v A B D F:ℝ} (i:Bool) (hd:0 < d) (hz:40*d≤4)
   (hA:d≤ A) (hAB:A≤ B) (hB:B≤1)
   (h:B-A=(1-d)*(v-y)) (hD:0≤ D)
   (he:D*(A+B+D/2)*(2*A*B+D*(A+B+D/2))= d^2*(1-d^2)*(B^2-A^2)^2)
   (hf:F*(1-d)^3=D*((1-d)^3+d*nu i*(6*(A*B-d)+3*(A+B)*D+D^2))):
   0 < nt d A B∧0≤ ng i d A B∧
   d^2*(1+d)*(v-y)^2*ng i d A B≤ nt d A B*F:=by
 have ha:=hd.trans_le hA
 have hb:=ha.trans_le hAB
 obtain ⟨h1,h2,h3⟩:=ng_prod hd hz hA hAB hB hD he
 have h4:=nr_pos hd.le hz hA hAB hB i
 have h5:D*nr i d A B≤ F*(1-d)^3:=by
   rw [hf]
   apply mul_le_mul_of_nonneg_left _ hD
   unfold nr
   cases i
   · simp only [Bool.false_eq_true,↓reduceIte,nu]
     have:0≤(A+B)*D:=by positivity
     linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg hd.le this,mul_nonneg hd.le (sq_nonneg D)]
   · have h6:0≤ B^2-A^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
     have h7:=h1.trans (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right (nc_bound hd.le hz).2.1 hd.le) h6)
     simp only [↓reduceIte,nu]
     linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonneg_left h7 hd.le,mul_nonneg hd.le (sq_nonneg D)]
 refine ⟨h3,mul_nonneg (by positivity) h4,?_⟩
 apply le_of_mul_le_mul_right _ (pow_pos (show 0 < 1-d by grind_linarith -abstractProof) 3)
 rw [h] at h2
 unfold ng
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) nr i d A B*h2+nt d A B*h5
abbrev ng_young {T G F J s d x w l M N:ℝ}
   (hd:0 < d) (hs:0≤ s) (hs1:s≤ d*(1-d/2))
   (hT:0 < T) (hG:0≤ G) (hJ:0≤ J)
   (h1:d^2*(1+d)*w^2*G≤ T*F)
   (h2:M^2*(1-d/2)^2*T^2*l^2≤ G*(T*((1+d)*J)+d^2*(1+d)^2*w^2*G)):
   2*M*N*x*s*(w*l)≤(N^2+x^2)*F+x^2*J:=by
 have hf:0≤ F:=nonneg_of_mul_nonneg_right (le_trans (by positivity) h1) hT
 have h3:M^2*s^2*(w*l)^2≤ F*(J+F):=by
   apply le_of_mul_le_mul_right _ (sq_pos_of_pos hT)
   have h4:T*((1+d)*J)+d^2*(1+d)^2*w^2*G≤(1+d)*T*(J+F):=by
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1+d)*h1
   have h5:=mul_le_mul_of_nonneg_left h4 hG
   have h6:=pow_le_pow_left₀ hs hs1 2
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) M^2*(w*l)^2*T^2*h6+d^2*w^2*(h2+h5)+T*(J+F)*h1
 apply le_of_sq_le_sq _ (by positivity)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 4*N^2*x^2*h3+sq_nonneg ((N^2-x^2)*F-x^2*J)
def nCubic (y:ℝ):=y^2*(3-2*y)
def nG (d A:ℝ):=nCubic ((A-d)/(1-d))
def nRoot (d r:ℝ):=Real.sqrt (d^2+(1-d^2)*r^2)
def ngJ (d c r:ℝ):=
 nRoot d r - d - (1-d)*r^2+c*(nG d (nRoot d r)-r^2)
abbrev n_cost_expr {d τ y r:ℝ} (hd:0≤ d) (hd':d < 1)
   (h:nRoot d r=d+(1-d)*y):
   ngJ d (d*τ) r*(1+d)= nj d τ y:=by
 have hpos:0 < 1-d:=sub_pos.mpr hd'
 have h0:(d+(1-d)*y)^2= d^2+(1-d^2)*r^2:=by
   have hs:0≤1-d^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hd,hd']
   rw [← h]
   exact Real.sq_sqrt (by positivity)
 have he:(1+d)*r^2= y*((1-d)*y+2*d):=by
   apply mul_left_cancel₀ hpos.ne'
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) -h0
 have hv:(d+(1-d)*y-d)/(1-d)= y:=by field_simp; (clear * -;grobner -abstractProof)
 unfold ngJ nj nG nCubic
 rw [h,hv]
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (d-1-d*τ)*he
lemma nG_change {d A B a b D:ℝ} (hd:d < 1) (hD:D=a+b-A-B)
   (h:a^2+b^2=A^2+B^2):
   (nG d a+nG d b-nG d A-nG d B)*(1-d)^3 =
     D*(6*(A*B-d)+3*(A+B)*D+D^2):=by
 have hg (x:ℝ):nG d x*(1-d)^3=(x-d)^2*(3*(1-d)-2*(x-d)):=by
   unfold nG nCubic
   have h1:=sub_pos.mpr hd
   field_simp
 rw [sub_mul,sub_mul,add_mul,hg,hg,hg,hg,hD]
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 3*(1+d-a-b)*h
lemma n_arg {d r:ℝ} (hd:0≤ d) (hd':d < 1) (hr:0≤ r) (hr':r≤1):
   ∃ y:ℝ,0≤ y∧y≤1∧nRoot d r= d+(1-d)*y:=by
 have h:=sub_pos.mpr hd'
 have h1:0≤1-d^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hl:d≤ nRoot d r:=Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (by positivity))
 have hu:nRoot d r≤1:=by
   apply Real.sqrt_le_one.mpr
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg h1 (by nlinarith («discharger»:=by clear * -;grobner -abstractProof):0≤1-r^2)]
 exact ⟨(nRoot d r-d)/(1-d),div_nonneg (sub_nonneg.mpr hl) h.le,
   (div_le_one h).mpr (by grind_linarith -abstractProof),by rw [mul_div_cancel₀ _ h.ne'];(clear * -;grobner -abstractProof)⟩
abbrev ng_end {d s x r u N:ℝ} (i:Bool) (hd:0 < d) (hz:40*d≤4)
   (hs:0≤ s) (hs1:s≤ d*(1-d/2)) (hr:0≤ r) (hu:r≤ u) (hu':u≤1):
   2*nMax d*N*x*s*(nG d (nRoot d u)-nG d (nRoot d r)) ≤
   (N^2+x^2)*(ngJ d (d*nu i) (mix (d^2) r u)+ngJ d (d*nu i) (mix (d^2) u r)-
     (ngJ d (d*nu i) r+ngJ d (d*nu i) u))+
   x^2*(nEta d*ngJ d (d*nu i) r+nR d*ngJ d (d*nu i) u):=by
 have hq:0 < 1-d^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 obtain ⟨y,hy,hy',ha⟩:=n_arg hd.le (by grind_linarith -abstractProof) hr (hu.trans hu')
 obtain ⟨v,hv,hv',hb⟩:=n_arg hd.le (by grind_linarith -abstractProof) (hr.trans hu) hu'
 let A:=nRoot d r
 let B:=nRoot d u
 have hA:d≤ A:=by unfold A;rw [ha];exact le_add_of_nonneg_right (mul_nonneg (by grind_linarith -abstractProof) hy)
 have hB:B≤1:=by unfold B;rw [hb];linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonneg_left hv' (show 0≤1-d by grind_linarith -abstractProof)]
 have hAB:A≤ B:=Real.sqrt_le_sqrt (add_le_add le_rfl
   (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr (hr.trans hu)).mpr hu) hq.le))
 have hsq (r:ℝ):nRoot d r ^ 2= d^2+(1-d^2)*r^2:=Real.sq_sqrt (by positivity)
 have hmix (r u:ℝ):mix (d^2) r u ^ 2=(1-d^2)*r^2+d^2*u^2:=Real.sq_sqrt (by positivity)
 let T:=fun r u=>nRoot d (mix (d^2) r u)
 have ht (r u:ℝ):T r u ^ 2=(1-d^2)*nRoot d r^2+d^2*nRoot d u^2:=by
   unfold T;rw [hsq,hmix,hsq,hsq];(clear * -;grobner -abstractProof)
 have hbase (r u:ℝ):(1-d^2)*nRoot d r+d^2*nRoot d u≤ T r u:=by
   apply le_of_sq_le_sq _ (show 0≤ T r u from Real.sqrt_nonneg _)
   rw [ht]
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg (mul_nonneg hq.le (sq_nonneg d)) (sq_nonneg (nRoot d r-nRoot d u))]
 let D:=T r u+T u r-A-B
 have hn:0≤ D:=by unfold D A B; linarith («discharger»:=by clear * -;grobner -abstractProof) only [hbase r u,hbase u r]
 let J:=ngJ d (d*nu i) r+ngJ d (d*nu i) u
 let F:=ngJ d (d*nu i) (mix (d^2) r u)+ngJ d (d*nu i) (mix (d^2) u r)-J
 have h1:d < 1:=by grind_linarith -abstractProof
 have he:mix (d^2) r u^2+mix (d^2) u r^2=r^2+u^2:=by rw [hmix,hmix];(clear * -;grobner -abstractProof)
 have hc:=nG_change (A:=A) (B:=B) (a:=T r u) (b:=T u r) (D:=D) h1 rfl
   (by unfold A B;linarith («discharger»:=by clear * -;grobner -abstractProof) only [ht r u,ht u r])
 obtain ⟨hT,hG,hg⟩:=ng_gain (F:=F) (D:=D) (y:=y) (v:=v) i hd hz hA hAB hB
   (by unfold A B; rw [ha,hb];(clear * -;grobner -abstractProof)) hn (by
     rw [show (B^2-A^2)^2=(B-A)^2*(A+B)^2 by (clear * -;grobner -abstractProof),← mul_assoc]
     exact new_prod (ht r u) (ht u r) rfl) (by
     unfold F J ngJ
     unfold D A B T at hc ⊢
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) d*nu i*hc+(d-1-d*nu i)*(1-d)^3*he)
 let I:=nEta d*ngJ d (d*nu i) r+nR d*ngJ d (d*nu i) u
 have hj:(1+d)*I=nEta d*nj d (nu i) y+nR d*nj d (nu i) v:=by
   unfold I
   rw [mul_comm,add_mul,mul_assoc (nEta d),mul_assoc (nR d),n_cost_expr hd.le h1 ha,n_cost_expr hd.le h1 hb]
 have hj0:0≤ I:=by
   apply nonneg_of_mul_nonneg_right _ (show 0 < 1+d by positivity)
   rw [hj]
   exact add_nonneg (mul_nonneg (by unfold nEta;positivity) (nj_pos hd.le hz hy hy' i)) (mul_nonneg (by unfold nR;positivity) (nj_pos hd.le hz hv hv' i))
 have hcross:nG d (nRoot d u)-nG d (nRoot d r)=(v-y)*nf y v:=by
   have h0:0 < 1-d:=by grind_linarith -abstractProof
   unfold nG nCubic nf
   rw [ha,hb,add_sub_cancel_left,add_sub_cancel_left]
   field_simp
   grobner -abstractProof
 have hy0:y≤ v:=by
   apply le_of_mul_le_mul_left _ (show 0 < 1-d by grind_linarith -abstractProof)
   unfold A B at hAB
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [ha,hb,hAB]
 have hp:=np6_pos i hy hy0 hv hv' hd.le hz ha hb
 dsimp only at hp
 rw [← hj] at hp
 have hmain:=ng_young (x:=x) (N:=N) hd hs hs1 hT hG hj0 hg hp
 rw [hcross]
 exact hmain
def kQ (d:ℝ):=33/40-39/50*d
def kT (d m:ℝ):=1/8+kQ d*m
def kM (d s m:ℝ):=ngJ d (s*kT d m)
def kS (d s r:ℝ):=s*kQ d*(nG d (nRoot d r)-r^2)
lemma q_nonneg {d:ℝ} (hz:40*d≤4):0≤ kQ d:=by
 unfold kQ; grind_linarith -abstractProof
lemma kT_range {d m:ℝ} (hd:0≤ d) (hz:40*d≤4) (hm:|m|≤1):
   -(7/10)≤ kT d m∧kT d m≤19/20:=by
 have h:=abs_le.mp hm
 have hq:=q_nonneg hz
 have ht:kQ d≤33/40:=by unfold kQ; grind_linarith -abstractProof
 unfold kT
 constructor<;>linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonneg_left h.1 hq,
   mul_le_mul_of_nonneg_left h.2 hq,ht]
abbrev k_blend {d s m x r u N:ℝ} (hd:0 < d) (hz:40*d≤4)
   (hs:0≤ s) (hs1:s≤ d*(1-d/2)) (hm:|m|≤1)
   (hr:0≤ r) (hu:r≤ u) (hu':u≤1):
   2*nMax d*N*x*s*(nG d (nRoot d u)-nG d (nRoot d r)) ≤
   (N^2+x^2)*(kM d s m (mix (d^2) r u)+kM d s m (mix (d^2) u r)-
     (kM d s m r+kM d s m u))+
   x^2*(nEta d*kM d s m r+nR d*kM d s m u):=by
 have hsd:s≤ d:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hs1,sq_nonneg d]
 let c:=s*kT d m
 obtain ⟨hl,hh⟩:=kT_range hd.le hz hm
 have h1:d*nu true≤ c:=by
   unfold c
   simp only [nu,↓reduceIte]
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hsd,mul_le_mul_of_nonneg_left hl hs]
 have h2:c≤ d*nu false:=by
   unfold c
   simp only [nu,Bool.false_eq_true,↓reduceIte]
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hsd,mul_le_mul_of_nonneg_left hh hs]
 let a:=mix (d^2) r u
 let b:=mix (d^2) u r
 let H (t:ℝ):=nG d (nRoot d t)-t^2
 let V:=(N^2+x^2)*(H a+H b-(H r+H u))+x^2*(nEta d*H r+nR d*H u)
 let R (z:ℝ):=(N^2+x^2)*(ngJ d z a+ngJ d z b-(ngJ d z r+ngJ d z u))+
   x^2*(nEta d*ngJ d z r+nR d*ngJ d z u)
 obtain ⟨i,hi⟩:∃ i:Bool,R (d*nu i)≤ R c:=by
   have he (z:ℝ):R z= R 0+z*V:=by unfold R V H ngJ;(clear * -;grobner -abstractProof)
   rcases le_total 0 V with h|h
   · exact ⟨true,by rw [he,he c];exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h1 h)⟩
   exact ⟨false,by rw [he,he c];exact add_le_add le_rfl (mul_le_mul_of_nonpos_right h2 h)⟩
 exact (ng_end i hd hz hs hs1 hr hu hu').trans hi
lemma k_shift (d s m b r:ℝ):kM d s (m+b) r= kM d s m r+b*kS d s r:=by
 unfold kM ngJ kT kS
 grobner -abstractProof
abbrev k_slope {d s m r:ℝ} (hd:0 < d) (hz:40*d≤4)
   (hs:0≤ s) (hsd:s≤ d) (hm:|m|≤1) (hr:0≤ r) (hr':r≤1):
   0≤ kM d s m r∧-(12/5)*d^2*kM d s m r≤ kS d s r∧
   kS d s r≤12/5*d*kM d s m r:=by
 have hd1:d < 1:=by grind_linarith -abstractProof
 obtain ⟨y,hy,hy',ha⟩:=n_arg hd.le hd1 hr hr'
 let j:=y*(1-y)
 let v:=(1+d)*y-d
 have hj:0≤ j:=mul_nonneg hy (sub_nonneg.mpr hy')
 have hv:-d≤ v:=by unfold v; linarith («discharger»:=by clear * -;grobner -abstractProof) only [show 0≤(1+d)*y by positivity]
 have hu:v≤1:=by unfold v; nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hy',mul_le_mul_of_nonneg_left hy' hd.le]
 have hc (a:ℝ):ngJ d a r*(1+d)=j*((1-d)^2+2*a*v):=by
   have h:=n_cost_expr (τ:=a/d) hd.le hd1 ha
   unfold nj at h
   rw [mul_assoc 2 d (a/d),mul_div_cancel₀ _ hd.ne'] at h
   exact h
 have he:kS d s r*(1+d)=j*(2*s*kQ d*v):=by
   have h0:=hc 0
   have h1:=hc (s*kQ d)
   unfold kS
   unfold ngJ at h0 h1
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h1-h0
 let R:=(1-d)^2+2*(s*kT d m)*v
 have hR:2*kQ d≤12/5*R:=by
   obtain ⟨hl,hr0⟩:=kT_range hd.le hz hm
   have h:-(7/10)≤ kT d m*v:=by
     rcases le_total 0 (kT d m) with h|h
     · linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonneg_left hv h,mul_le_mul_of_nonneg_right hr0 hd.le,hz]
     linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonpos_left hu h,hl]
   unfold R kQ
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonneg_left h hs,hsd,hz,sq_nonneg d]
 have hp:=q_nonneg hz
 have hr0:0≤ R:=by grind_linarith -abstractProof
 have hr1:kM d s m r*(1+d)=j*R:=hc _
 have hs1:s*kQ d≤ d*kQ d:=mul_le_mul_of_nonneg_right hsd hp
 have hp':0 < 1+d:=by positivity
 refine ⟨nonneg_of_mul_nonneg_left (by rw [hr1]; exact mul_nonneg hj hr0) hp',?_,?_⟩
 · apply le_of_mul_le_mul_right _ hp'
   rw [mul_assoc _ (kM _ _ _ _),hr1,he]
   have ht:=mul_le_mul_of_nonneg_left hv (show 0≤ s*kQ d by positivity)
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*j*ht+2*d*j*hs1+j*d^2*hR
 apply le_of_mul_le_mul_right _ hp'
 rw [mul_assoc _ (kM _ _ _ _),hr1,he]
 have ht:=mul_le_mul_of_nonneg_left hu (show 0≤ s*kQ d by positivity)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*j*ht+2*j*hs1+j*d*hR
def kN (_:ℝ):ℝ:=1
def kV (x:ℝ):=1+x^2
def kA (d x:ℝ):=
 kV x-x^2*(nEta d+54/100*d*x)
def kB (d x:ℝ):=
 kV x-x^2*(nR d+21/10*d*x)
lemma k_eta {d:ℝ} (hd:0≤ d) (hz:40*d≤4):
   81/100≤ nEta d∧nEta d≤6/5∧19/100≤ nR d∧nR d≤1:=by
 unfold nEta nR; refine ⟨?_,?_,?_,?_⟩<;>nlinarith («discharger»:=by clear * -;grobner -abstractProof)
lemma k_prices {x d:ℝ} (hd:0≤ d) (hz:40*d≤4)
   (hx:0≤ x) (hu:x≤1):0≤ kA d x∧0≤ kB d x:=by
 obtain ⟨he,he',hf,hf'⟩:=k_eta hd hz
 have h:=mul_le_of_le_one_right hd hu
 have ha:nEta d+54/100*d*x≤2:=by grind_linarith -abstractProof
 have hb:nR d+21/10*d*x≤2:=by grind_linarith -abstractProof
 have ht:x^2≤1:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 unfold kA kB kV
 constructor
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) x^2*ha+ht
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) x^2*hb+ht
abbrev k_pair {d s m x r u:ℝ} (hd:0 < d) (hz:40*d≤4)
   (hs:0≤ s) (hs1:s≤ d*(1-d/2)) (hm:|m|+x≤1) (hx:0≤ x)
   (hr:0≤ r) (hu:r≤ u) (hu':u≤1):
   kA d x*kM d s (m-x) r+kB d x*kM d s (m+x) u+
     (2*nMax d*kN x*x*s)*(u^2-r^2) ≤
   kV x*(kM d s m (mix (d^2) r u)+kM d s m (mix (d^2) u r)):=by
 have hsd:s≤ d:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hs1,sq_nonneg d]
 have hm1:|m-x|≤1:=by rw [abs_le]; constructor<;>linarith («discharger»:=by clear * -;grobner -abstractProof) [le_abs_self m,neg_le_abs m]
 have hm2:|m+x|≤1:=by rw [abs_le]; constructor<;>linarith («discharger»:=by clear * -;grobner -abstractProof) [le_abs_self m,neg_le_abs m]
 obtain ⟨_,hl,hl'⟩:=k_slope hd hz hs hsd hm1 hr (hu.trans hu')
 obtain ⟨_,ht,ht'⟩:=k_slope hd hz hs hsd hm2 (hr.trans hu) hu'
 have h1:=k_blend (N:=kN x) (x:=x) hd hz hs hs1 (m:=m) (by grind_linarith -abstractProof) hr hu hu'
 have h2:kM d s m r=kM d s (m-x) r+x*kS d s r:=by
   simpa using k_shift d s (m-x) x r
 have h3:kM d s m u=kM d s (m+x) u-x*kS d s u:=by
   rw [k_shift d s m x u];(clear * -;grobner -abstractProof)
 have h4:2*nMax d*kN x*x*s*(nG d (nRoot d u)-nG d (nRoot d r)) =
     (2*nMax d*kN x*x*s)*(u^2-r^2)+x*(kS d s u-kS d s r):=by
   unfold kS nMax kQ kN;(clear * -;grobner -abstractProof)
 rw [h4,h2,h3] at h1
 have h5:=(k_slope hd hz hs hsd hm1 hr (hu.trans hu')).1
 have h6:=(k_slope hd hz hs hsd hm2 (hr.trans hu) hu').1
 obtain ⟨he,he',hf,hf'⟩:=k_eta hd.le hz
 have h7:(nEta d-1)*kS d s r≤54/100*d*kM d s (m-x) r:=by
   rcases le_total 1 (nEta d) with h|h
   · linear_combination (nEta d-1)*hl' + 12/5*d*kM d s (m-x) r*he' +
       6/100*d*h5
   have hi:(12/5)*d*(1-nEta d)≤54/100:=by
     linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonneg_left he hd.le,hz]
   linear_combination (1-nEta d)*hl+d*kM d s (m-x) r*hi
 have h8:(1-nR d)*kS d s u≤21/10*d*kM d s (m+x) u:=by
   have hi:12/5*(1-nR d)≤21/10:=by grind_linarith -abstractProof
   linear_combination (1-nR d)*ht' + d*kM d s (m+x) u*hi
 unfold kA kB kV kN
 unfold kN at h1
 linear_combination h1+x^3*(h7+h8)
def kP (d m:ℝ):=(1-m^2)*
   ((412337-136987*m+12825*m^2+50962*m^3+32664*m^4)+
    10*d*((0-39000)+100313*m+31415*m^2-44741*m^3-23147*m^4))/1000000
def kPoly (D m:SExpr):=
 (1-m^2)*((412337-136987*m+12825*m^2+50962*m^3+32664*m^4)+
   D*((0-39000)+100313*m+31415*m^2-44741*m^3-23147*m^4))
def kRec (D m x:SExpr):=
 let v:=1+x^2
 let a:=1000*v-x^2*(810+70*D+320*D^2+54*D*x)
 let b:=1000*v-x^2*(190+300*D+260*D^2+210*D*x)
 a*kPoly D (m-x)+b*kPoly D (m+x)+1000000*(1650-156*D)*x^2-
   2000*v*kPoly D m
set_option maxHeartbeats 1600000 in
lemma kRec_check:
   (kRec Z ((2*Y-1)*(1-X)) X).closedTest 180 10 8 0 20 15 4:=by decide +kernel
lemma ev_kPoly {x y z d m:ℝ} {u r:SExpr}
   (hu:u.ev x y z=10*d) (hr:r.ev x y z=m):
   (kPoly u r).ev x y z=1000000*kP d m:=by
 unfold kPoly
 simp only [evalMinus,evalTimes,evalPlus,evalPower,evalNat,hu,hr]
 norm_num
 unfold kP;(clear * -;grobner -abstractProof)
abbrev k_step {d m x:ℝ} (hd:0≤ d) (hz:40*d≤4)
   (hx:0≤ x) (hm:|m|+x≤1):
   2*kV x*kP d m≤ kA d x*kP d (m-x)+kB d x*kP d (m+x)+4*nMax d*kN x*x^2:=by
 have hx1:x≤1:=by linarith [abs_nonneg m]
 obtain ⟨y,hy,hy',he⟩:∃ y:ℝ,0≤ y∧y≤1∧(2*y-1)*(1-x)=m:=by
   rcases hx1.eq_or_lt with h|h
   · exact ⟨0,le_rfl,zero_le_one,by linarith [le_abs_self m,neg_le_abs m]⟩
   have ht:0 < 1-x:=by grind_linarith -abstractProof
   refine ⟨(m+1-x)/(2*(1-x)),div_nonneg (by linarith [neg_le_abs m]) (by positivity),
     (div_le_one (by positivity)).mpr (by linarith [le_abs_self m]),?_⟩
   field_simp
   grobner -abstractProof
 have h:=closedOk kRec_check hx hx1 hy hy' (show 0≤10*d by positivity) (by grind_linarith -abstractProof)
 let M:=(2*Y-1)*(1-X)
 have hM:M.ev x y (10*d)=m:=by
   change (((↑(2:ℕ):ℝ)*y-↑(1:ℕ))*(↑(1:ℕ)-x))=m
   norm_num;exact he
 have hD:Z.ev x y (10*d)=10*d:=rfl
 have hX:X.ev x y (10*d)=x:=rfl
 have hL:(M-X).ev x y (10*d)=m-x:=by rw [evalMinus,hM,hX]
 have hR:(M+X).ev x y (10*d)=m+x:=by rw [evalPlus,hM,hX]
 change 0≤(kRec Z M X).ev x y (10*d) at h
 unfold kRec at h
 dsimp only at h
 simp only [ev_kPoly hD hL,ev_kPoly hD hM,ev_kPoly hD hR,
   evalMinus,evalTimes,evalPlus,evalPower,evalNat,hD,hX] at h
 norm_num at h
 unfold kA kB kV kN nEta nR nMax
 linear_combination (1/1000000000)*h
end HalfOrder
namespace HalfOrder
def aug (z r:ℝ):=
 Real.sqrt (z^2+(1-z^2)*r^2) - z - (1-z)*r^2
abbrev aug_resid {z p r t:ℝ} (hz:0≤ z) (hz':z^2= p)
   (hp:0≤1-p) (ht:t≤1):
   aug z r+z*t+(1-z)*r^2≤ mix p r t:=by
 have ho:z*t≤ mix p r t:=by
   unfold mix
   apply Real.le_sqrt_of_sq_le
   rw [mul_pow,hz']
   exact le_add_of_nonneg_left (by positivity)
 have hm:0≤ z*(1-t):=mul_nonneg hz (sub_nonneg.mpr ht)
 have hv:mix p r t ^ 2=(1-p)*r^2+p*t^2:=by
   have h:0≤ p:=hz' ▸ sq_nonneg z
   exact Real.sq_sqrt (by positivity)
 have hq:Real.sqrt (z^2+(1-z^2)*r^2)≤ mix p r t+z*(1-t):=by
   apply Real.sqrt_le_iff.mpr
   refine ⟨add_nonneg (Real.sqrt_nonneg _) hm,?_⟩
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*mul_le_mul_of_nonneg_right ho hm - hv+(t^2-r^2)*hz'
 unfold aug
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [hq]
abbrev aug_bound {z w r t:ℝ} (hz:0≤ z) (hw:0≤ w) (hw':w^2=1-z^2)
   (hr:0≤ r) (hr':r≤1) (ht':t≤1):
   aug z r+(z+w)*(t-t^2)+(z+w-1)*(t^2-r^2) ≤
     mix (z^2) r t+mix (z^2) t r - (r^2+t^2):=by
 have hp:0≤1-z^2:=hw' ▸ sq_nonneg w
 have ha:=aug_resid (r:=r) hz rfl hp ht'
 have hb:=aug_resid (r:=r) hw hw' (by linarith («discharger»:=by clear * -;grobner -abstractProof) [sq_nonneg z]) ht'
 have hs:0≤ aug w r:=by
   unfold aug
   rw [sub_nonneg,le_sub_iff_add_le]
   apply Real.le_sqrt_of_sq_le
   have hh:0≤1-r^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hr,hr']
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) mul_nonneg (mul_nonneg (sq_nonneg (1-w)) (sq_nonneg r)) hh
 rw [show mix (1-z^2) r t= mix (z^2) t r by unfold mix; congr 1;(clear * -;grobner -abstractProof)] at hb
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [ha,hb,hs]
end HalfOrder
namespace HalfOrder
open OMA.S_arxiv_2410_10147
namespace OrderStep
variable {n:ℕ}
abbrev first_bounds {f:Cube n→ Bool} (hf:Ordered f):
   0≤ inf₁ f∧|bias f|+inf₁ f≤1:=by
 cases n with
 | zero=>
   have h:=mass_range f
   rw [bias,inf₁,add_zero,abs_le]
   constructor
   · exact le_rfl
   constructor<;>grind_linarith -abstractProof
 | succ n=>
   rw [bias,inf₁,mass_step]
   refine ⟨sub_nonneg.mpr (mass_mono (cut_mono hf)),?_⟩
   rw [← le_sub_iff_add_le,abs_le]
   constructor<;>linarith («discharger»:=by clear * -;grobner -abstractProof) only [mass_range (secAt f true),mass_range (secAt f false)]
lemma split_bounds {f:Cube (n+1)→ Bool} (hf:Ordered f):
   bias (secAt f false)= bias f - inf₁ f∧
   bias (secAt f true)= bias f+inf₁ f∧
   inf₁ (secAt f false)+inf₁ (secAt f true)≤2*inf₁ f:=by
 refine ⟨by rw [bias,bias,inf₁,mass_step f]; (clear * -;grobner -abstractProof),by rw [bias,bias,inf₁,mass_step f]; (clear * -;grobner -abstractProof),?_⟩
 cases n with
 | zero=>rw [inf₁,inf₁]; linarith («discharger»:=by clear * -;grobner -abstractProof) only [(first_bounds hf).1]
 | succ n=>
   have h:=mass_mono (cut_mid hf)
   rw [inf₁,inf₁,inf₁,mass_step (secAt f true),mass_step (secAt f false)]
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [h]
abbrev k_ind {ρ d s:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1)
   (hp:(1-ρ)/2= d^2) (hd:0 < d) (hz:40*d≤4)
   (hs:0≤ s) (hs1:s≤ d*(1-d/2)) {f:Cube n→ Bool} (hf:Ordered f):
   s*kP d (bias f)≤2*moment ρ (kM d s (bias f)) f:=by
 induction n with
 | zero=>
   let e:Cube 0:=fun i=>Fin.elim0 i
   have he:f= fun _=>f e:=funext fun x=>congrArg f (Subsingleton.elim x e)
   have hv (b:Bool) (x:Cube 0):noise ρ (fun _=>b) x=(if b then (1:ℝ) else 0):=
     T_const ρ _ _
   rw [he,bias,mass,avg_const,moment]
   simp only [hv,avg_const]
   have h:0 < 1-d:=by grind_linarith -abstractProof
   cases f e<;>norm_num [kP,kM,ngJ,nRoot,Real.sqrt_sq hd.le,nG,nCubic]
   all_goals field_simp
   all_goals ring_nf
   all_goals norm_num
 | succ n ih=>
   obtain ⟨hx,hm⟩:=first_bounds hf
   obtain ⟨hl,hr,_⟩:=split_bounds hf
   have ha:=ih (cut_ordered hf false)
   have hb:=ih (cut_ordered hf true)
   rw [hl] at ha
   rw [hr] at hb
   let m:=bias f
   let x:=inf₁ f
   let c:=kV x
   have hv:x≤1:=by unfold x;linarith («discharger»:=by clear * -;grobner -abstractProof) [abs_nonneg (bias f)]
   have hc:0 < kV x:=by unfold kV; positivity
   obtain ⟨hA,hB⟩:=k_prices hd.le hz hx hv
   have hh:=moment_step hρ hρ' f (cut_mono hf) (fun t=>c*kM d s m t)
     (kM d s (m-x)) (kM d s (m+x)) (a:=kA d x) (b:=kB d x)
     (c:=2*nMax d*kN x*x*s) (by
       rw [hp]
       intro r u h1 h2 h3
       rw [← mul_add]
       exact k_pair hd hz hs hs1 hm hx h1 h2 h3)
   have hj:moment ρ (fun t=>c*kM d s m t) f= c*moment ρ (kM d s m) f:=avg_const_mul _ _
   rw [hj] at hh
   change _ + _ + _*inf₁ f≤2*(c*moment ρ (kM d s m) f) at hh
   apply le_of_mul_le_mul_left _ hc
   unfold c m x at hh
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hh+(s/2)*k_step hd.le hz hx hm +
     (kA d (inf₁ f)/2)*ha+(kB d (inf₁ f)/2)*hb
def shadow (ρ:ℝ) (G:ℝ→ ℝ) (f:Cube (n+1)→ Bool):=
 avg (fun x:Cube n=>G (Real.sqrt (noise ρ f (Fin.cons false x))))
def half (g:Cube (n+1)→ ℝ) (x:Cube (n+1)):=
 if x 0 then 0 else g x
lemma avgHalf (g:Cube (n+1)→ ℝ):
   avg (half g)= avg (fun y:Cube n=>g (Fin.cons false y))/2:=by
 rw [avg_succ]
 simp only [half,Fin.cons_zero,Bool.false_eq_true,if_false,if_true,avg_const,zero_add]
lemma half_mass (ρ:ℝ) (f:Cube (n+1)→ Bool):
   avg (half (noise ρ f))= mass f/2-ρ*inf₁ f/4:=by
 rw [avgHalf,inf₁,mass_step]
 simp only [post_step,avg_add,avg_const_mul,mean_post,bit,Bool.false_eq_true,if_false]
 grobner -abstractProof
lemma half_sub (g h:Cube (n+1)→ ℝ):
   avg (half (fun x=>g x-h x))= avg (half g)-avg (half h):=by
 rw [avgHalf,avgHalf,avgHalf,avg_sub]; (clear * -;grobner -abstractProof)
abbrev depth_two {ρ:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1)
   (f:Cube (n+2)→ Bool) (hf:Ordered f)
   (K G H:ℝ→ ℝ) {a b c d:ℝ}
   (hstep:∀ r u:ℝ,0≤ r→ r≤ u→ u≤1 →
     let F:=K (mix ((1-ρ)/2) r u)+K (mix ((1-ρ)/2) u r)
     (a+b)*G r+H u+(c-d)*(u^2-r^2)≤ F∧a*G r+H u+(c+d)*(u^2-r^2)≤ F):
   let L:=secAt f false
   let R:=secAt f true
   a*moment ρ G L+moment ρ H R+c*inf₁ f+
     b/2*shadow ρ G L+d*ρ/2*(inf₁ R-inf₁ L)≤2*moment ρ K f:=by
 intro L R
 let Q (g:Cube (n+1)→ Bool) x:=Real.sqrt (noise ρ g x)
 let A x:=G (Q L x)
 let B x:=H (Q R x)
 let D x:=noise ρ R x-noise ρ L x
 have he:∀ x,(a*A x+B x+(c+d)*D x)+b*half A x-2*d*half D x ≤
     K (Real.sqrt (noise ρ f (Fin.cons false x)))+K (Real.sqrt (noise ρ f (Fin.cons true x))):=by
   intro x
   have ht:Q L x≤ Q R x:=by
     apply Real.sqrt_le_sqrt
     rw [noise_eq_T,noise_eq_T]
     apply Finset.sum_le_sum
     intro y _
     apply mul_le_mul_of_nonneg_right _ (kernel_nonneg (by grind_linarith -abstractProof) hρ' x y)
     have hy:L y≤ R y:=cut_mono hf y
     dsimp only
     cases ha:L y<;>cases hb:R y<;>simp [ha,hb] at hy ⊢
     exact (show ¬ true≤ false by decide) hy |>.elim
   have hx:=hstep _ _ (Real.sqrt_nonneg _) ht
     (Real.sqrt_le_one.mpr (noise_le_one hρ hρ' _ _))
   obtain ⟨h1,h2⟩:=mix_step hρ hρ' f x
   rw [h1,h2]
   unfold Q at hx
   rw [Real.sq_sqrt (noise_nonneg hρ hρ' _ _),Real.sq_sqrt (noise_nonneg hρ hρ' _ _)] at hx
   change _≤ K (mix _ (Q L x) (Q R x))+K (mix _ (Q R x) (Q L x))
   unfold half A B D Q
   split_ifs<;>linarith («discharger»:=by clear * -;grobner -abstractProof) only [hx.1,hx.2]
 have hh:=avg_mono he
 rw [avg_sub,avg_add,avg_add,avg_add,avg_const_mul,avg_const_mul,avg_const_mul,avg_const_mul,
   avg_add,avgHalf] at hh
 unfold D at hh
 rw [avg_sub,mean_post,mean_post,half_sub,half_mass,half_mass] at hh
 unfold moment shadow
 rw [avg_succ (fun x=>K (Real.sqrt (noise ρ f x))),inf₁]
 unfold A B Q at hh
 unfold L R at hh ⊢
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [hh]
end OrderStep
end HalfOrder
namespace HalfOrder
def bMix (p r u:ℝ):=
 let D:=u^2-r^2
 4*(p*(1-p))*D^2*(u^4+r^2*u^2+r^4-p*(1-p)/2*D^2)
lemma bump_pair {p r u:ℝ} (hp:0≤ p) (hp':p≤1):
   bump (mix p r u)+bump (mix p u r)=bump r+bump u+bMix p r u:=by
 have h:0≤1-p:=sub_nonneg.mpr hp'
 have he (r u:ℝ):mix p r u ^ 2=(1-p)*r^2+p*u^2:=Real.sq_sqrt (by positivity)
 have he' (r u:ℝ):mix p r u ^ 8=((1-p)*r^2+p*u^2)^4:=by
   rw [← he];(clear * -;grobner -abstractProof)
 unfold bump bMix
 rw [he,he,he',he']
 grobner -abstractProof
abbrev bMix_range {p r u:ℝ} (hp:0≤ p) (hp':p≤1/100)
   (hr:0≤ r) (hu:r≤ u) (hu':u≤1):
   let D:=u^2-r^2
   let Z:=p*(1-p)
   199/50*Z*D*(u^6-r^6)≤ bMix p r u∧bMix p r u≤4*Z*D:=by
 intro D Z
 have hd:0≤ D:=sub_nonneg.mpr (pow_le_pow_left₀ hr hu _)
 have hz:0≤ Z:=mul_nonneg hp (by grind_linarith -abstractProof)
 have hz':Z≤1/100:=by unfold Z;nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hv:u^6-r^6≤1:=sub_le_self _ (by positivity) |>.trans
   (pow_le_one₀ (hr.trans hu) hu')
 change _≤4*Z*D^2*(u^4+r^2*u^2+r^4-Z/2*D^2)∧bMix p r u≤4*Z*D
 have eq:D*(u^4+r^2*u^2+r^4)=u^6-r^6:=by unfold D;(clear * -;grobner -abstractProof)
 have hh:D^2≤ u^4+r^2*u^2+r^4:=by unfold D;linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg (sq_nonneg r) (sq_nonneg u)]
 change _∧4*Z*D^2*(u^4+r^2*u^2+r^4-Z/2*D^2)≤ _
 clear_value D Z
 constructor
 · linear_combination 2*Z*D^4*hz' + Z*D^2/50*hh - 199/50*Z*D*eq
 · linear_combination 4*Z*D*eq+4*Z*D*hv+2*sq_nonneg (Z*D^2)
end HalfOrder
namespace HalfOrder
abbrev bMix_delta {p r u:ℝ} (hp:0≤ p) (hp':p≤1/100)
   (hr:0≤ r) (hu:r≤ u) (hu':u≤1):
   199/50*(p*(1-p))*(u^2-r^2) ≤
     bMix p r u+r^2*(1-r^2)/25+6/25*(u-u^2):=by
 have hu0:=hr.trans hu
 have hd:=sub_nonneg.mpr (pow_le_pow_left₀ hr hu 2)
 have h1:=sub_nonneg.mpr (pow_le_one₀ hu0 hu' (n:=2))
 have h2:=sub_nonneg.mpr (pow_le_one₀ hr (hu.trans hu') (n:=2))
 have he:(u^2-r^2)*(1-u^6+r^6)≤ r^2*(1-r^2)+6*(u-u^2):=by
   have h3:r^6≤ r^2:=pow_le_pow_of_le_one hr (hu.trans hu') (by decide)
   have h4:u^2-r^2≤ u^2:=sub_le_self _ (by positivity)
   have h5:u^2-r^2≤1-r^2:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [h1]
   have h6:=sub_nonneg.mpr (pow_le_one₀ hu0 hu' (n:=6))
   have h7:u^2*(1-u^6)≤6*(u-u^2):=by
     have h:=(bump_span hu0 hu').2
     unfold bump at h; linarith («discharger»:=by clear * -;grobner -abstractProof) only [h]
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) mul_le_mul_of_nonneg_right h4 h6+h7 +
     mul_le_mul_of_nonneg_left h3 hd+mul_le_mul_of_nonneg_right h5 (sq_nonneg r)
 have hz:0≤199/50*(p*(1-p)):=by
   have:0≤1-p:=by grind_linarith -abstractProof
   positivity
 have hz':199/50*(p*(1-p))≤1/25:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hb:=(bMix_range hp hp' hr hu hu').1
 have hh:0≤ r^2*(1-r^2)+6*(u-u^2):=
   add_nonneg (mul_nonneg (sq_nonneg r) h2) (by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hu0,hu'])
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hb+mul_le_mul_of_nonneg_left he hz+mul_le_mul_of_nonneg_right hz' hh
end HalfOrder
namespace HalfOrder
abbrev extra_coeff {d y:ℝ} (hd:0≤ d) (hd':d≤1/10)
   (hy:0≤ y) (hy':y≤1):
   2*(9/25+5*d)*((1+d)*y-d)*(1+d) ≤
     24/25*((1-d)*y+2*d)*(1+d+(1-d)*y):=by
 have h:=sub_nonneg.mpr hy'
 have h0:0≤2-y:=by grind_linarith -abstractProof
 have h1:y*(1+y)+2*d≤((1-d)*y+2*d)*(1+d+(1-d)*y):=by
   have ht:0≤2*d*y*(1-y)+d^2*(2-y)*(1-y):=by positivity
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [ht]
 have h2:(18/25+10*d)*(1+d)^2≤18/25+348/25*d:=by
   nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hd,mul_le_mul_of_nonneg_left hd' hd,mul_le_mul_of_nonneg_left hd' (sq_nonneg d)]
 have h3:=mul_le_mul_of_nonneg_right h2 hy
 have h4:0≤(66/25*d+6/25*y)*(1-10*d):=mul_nonneg (by positivity) (by grind_linarith -abstractProof)
 have h5:0≤(64/25+10*d)*d^2:=by positivity
 linear_combination 24/25*h1+h3+h4+24/25*sq_nonneg (y-6*d)+h5
abbrev extra_bump {d r:ℝ} (hd:0 < d) (hd':d≤1/10)
   (hr:0≤ r) (hr':r≤1):
   (9/25+5*d)*(nG d (nRoot d r)-r^2)+r^2*(1-r^2)/25≤ bump r:=by
 have hpos:0 < 1-d:=by grind_linarith -abstractProof
 obtain ⟨y,hy,hy',ha⟩:=n_arg hd.le (by grind_linarith -abstractProof) hr hr'
 have h0:(d+(1-d)*y)^2= d^2+(1-d^2)*r^2:=by
   have hs:0≤1-d^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
   rw [← ha]
   exact Real.sq_sqrt (by positivity)
 have he:(1+d)*r^2= y*((1-d)*y+2*d):=by
   apply mul_left_cancel₀ hpos.ne'
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) -h0
 have hv:(d+(1-d)*y-d)/(1-d)= y:=by field_simp; (clear * -;grobner -abstractProof)
 have hc:=extra_coeff hd.le hd' hy hy'
 have hu:=sub_nonneg.mpr hy'
 have hl:r^2*(1-r^2)≤ bump r:=by
   have h:=pow_le_pow_of_le_one hr hr' (by decide:4≤8)
   unfold bump; linarith («discharger»:=by clear * -;grobner -abstractProof) only [h]
 apply le_trans _ hl
 apply le_of_mul_le_mul_right _ (show 0 < (1+d)^2 by positivity)
 unfold nG nCubic
 rw [ha,hv]
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) y*(1-y)*hc +
   (24/25*((1+d)*r^2+y*((1-d)*y+2*d)-(1+d))-(9/25+5*d)*(1+d))*he
end HalfOrder
namespace HalfOrder
abbrev bump_small {d r:ℝ} (hd:0 < d) (hd':d≤1/10)
   (hr:0≤ r) (hr':r≤1):
   (1-d)^2*bump r≤6*aug d r:=by
 have h0:0≤1-r^2:=sub_nonneg.mpr (pow_le_one₀ hr hr')
 have h1:bump r≤3*r^2*(1-r^2):=by
   unfold bump
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg (1-r^2)))
     (show 0≤2+r^2 by positivity)
 have hv:0≤1-d^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 let g:=nRoot d r
 have hg:g^2=d^2+(1-d^2)*r^2:=Real.sq_sqrt (by positivity)
 have hg':g≤1:=Real.sqrt_le_one.mpr (by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonneg hv h0])
 have ha:0≤ aug d r:=by
   change 0≤ g-d-(1-d)*r^2
   rw [sub_nonneg,le_sub_iff_add_le]
   apply Real.le_sqrt_of_sq_le
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) mul_nonneg (mul_nonneg (sq_nonneg (1-d)) (sq_nonneg r)) h0
 have h2:0≤2-(g+d+(1-d)*r^2):=by
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [hg',mul_nonneg (show 0≤1-d by grind_linarith -abstractProof) h0]
 change 0≤ g-d-(1-d)*r^2 at ha
 change _≤6*(g-d-(1-d)*r^2)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-d)^2*h1+3*mul_nonneg ha h2 - 3*hg
abbrev k_point {d s c r A h f:ℝ} (hd:0 < d) (hd':d≤1/10)
   (hr:0≤ r) (hr':r≤1) (hs:0≤ s) (hf:f≤0)
   (h0:-2*d*s*(A*c-h)≤(1-A)*(1-d)^2+6*s*f)
   (h1:2*s*(A*c-h)≤(1-A)*(1-d)^2+6*s*f):
   A*ngJ d (s*c) r≤ aug d r+s*f*bump r+s*h*(nG d (nRoot d r)-r^2):=by
 have hd1:d < 1:=by grind_linarith -abstractProof
 have hd2:0 < 1-d:=by grind_linarith -abstractProof
 obtain ⟨y,hy,hy',ha⟩:=n_arg hd.le hd1 hr hr'
 have hcost (a:ℝ):ngJ d a r*(1+d)=
     y*(1-y)*((1-d)^2+2*a*((1+d)*y-d)):=by
   have h:=n_cost_expr (τ:=a/d) hd.le hd1 ha
   unfold nj at h
   rw [mul_assoc 2 d (a/d),mul_div_cancel₀ _ hd.ne'] at h
   exact h
 have h3:aug d r= ngJ d 0 r:=by unfold ngJ; rw [zero_mul,add_zero];rfl
 have h4:0≤1-y:=sub_nonneg.mpr hy'
 have hc:A*ngJ d (s*c) r*(1-d)^2 ≤
     ngJ d (s*h) r*(1-d)^2+6*s*f*ngJ d 0 r:=by
   apply le_of_mul_le_mul_right _ (show 0 < 1+d by positivity)
   rw [add_mul,mul_assoc (6*s*f),mul_right_comm _ ((1-d)^2) (1+d),
     mul_right_comm _ ((1-d)^2) (1+d),mul_assoc A,hcost,hcost,hcost]
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) y*(1-y)^2*(1-d)^2*h0+y^2*(1-y)*(1-d)^2*h1
 have hb:=bump_small hd hd' hr hr'
 apply le_of_mul_le_mul_right _ (show 0 < (1-d)^2 by positivity)
 have h5:0≤ -s*f:=mul_nonneg_of_nonpos_of_nonpos (by grind_linarith -abstractProof) hf
 rw [h3] at hb ⊢
 unfold ngJ at hc hb ⊢
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hc+(-s*f)*hb
end HalfOrder
namespace HalfOrder
def chord (z c t:ℝ):=c*z-z^2*t*(1+t)*((1+11/20*(c*z))/4)
abbrev chord_aux {a v:ℝ} (ha:0≤ a) (ha':a≤1/10):
   v*(a-v)≤ a^2*((1+11/20*a)/4)*(1-v):=by
 let e:=(1+11/20*a)/4
 have he:e≤33/125:=by unfold e; grind_linarith -abstractProof
 have he':0≤ e:=by unfold e;positivity
 have h:(1+e*a)^2≤4*e:=by
   apply le_trans (pow_le_pow_left₀ (by positivity) (add_le_add_right
     (mul_le_mul_of_nonneg_right he ha) 1) 2)
   unfold e
   nlinarith («discharger»:=by clear * -;grobner -abstractProof) [mul_le_mul_of_nonneg_left ha' ha]
 change _≤ a^2*e*(1-v)
 linear_combination a^2/4*h+sq_nonneg (v-a*(1+e*a)/2)
abbrev chord_tan {z c t y X:ℝ} (hz:0 < z) (hz':z≤1/10)
   (hc:0≤ c) (ht:0≤ t) (ht':t < 1) (hk:t^2+c^2=1)
   (hy:0≤ y) (hx:0≤ X) (he:X^2=z^2+(y*(1-X))^2):
   chord z c t+t*(y/(1+y))≤ X:=by
 have H:c*z+t*(y*(1-X))≤ X:=by
   apply le_of_sq_le_sq _ hx
   calc
     _≤(t^2+c^2)*(z^2+(y*(1-X))^2):=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [sq_nonneg (t*z-c*(y*(1-X)))]
     _= X^2:=by rw [hk,one_mul,he]
 let b:=y/(1+y)
 have h1:b*(1+y)=y:=div_mul_cancel₀ _ (by positivity)
 have h2:0≤ b:=by unfold b;positivity
 have h3:b≤1:=(div_le_one (by positivity)).mpr (by grind_linarith -abstractProof)
 have h4:0 < 1-(1-t)*b:=by
   have hb:b < 1:=(div_lt_one (by positivity)).mpr (by grind_linarith -abstractProof)
   nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hb,mul_nonneg ht h2]
 have h5:c*z≤1/10:=(mul_le_of_le_one_left hz.le (show c≤1 by nlinarith («discharger»:=by clear * -;grobner -abstractProof))).trans hz'
 have h6:(1-t)*(z^2*(1+t))=(c*z)^2:=by linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) -z^2*hk
 have h7:=chord_aux (v:=(1-t)*b) (mul_nonneg hc hz.le) h5
 rw [← h6] at h7
 have h8:b*(c*z-(1-t)*b)≤ z^2*(1+t)*((1+11/20*(c*z))/4)*(1-(1-t)*b):=by
   apply le_of_mul_le_mul_left _ (sub_pos.mpr ht')
   simpa only [mul_assoc] using h7
 have h9:c*z*(1-b)+t*b≤ X*(1-(1-t)*b):=by
   apply le_of_mul_le_mul_right _ (show 0 < 1+y by positivity)
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) H+(t-c*z+X*(1-t))*h1
 apply le_of_mul_le_mul_right _ h4
 change (chord z c t+t*b)*(1-(1-t)*b)≤ _
 unfold chord
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) t*h8+h9
abbrev chord_unit {z c t y:ℝ} (hz:0 < z) (hz':z≤1/10)
   (hc:0≤ c) (ht:0≤ t) (ht':t < 1) (hk:t^2+c^2=1)
   (hy:0≤ y) (hy':y≤1):
   y^2+chord z c t*(1-y^2)+t*y*(1-y)≤ mix (z^2) y 1:=by
 have h:0≤1-z^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 rcases hy'.eq_or_lt with h1|h1
 · rw [h1];unfold mix;ring_nf;norm_num
 have hd:0 < 1-y^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 let g:=mix (z^2) y 1
 have hg:g^2=(1-z^2)*y^2+z^2*1^2:=Real.sq_sqrt (by positivity)
 let X:=(g-y^2)/(1-y^2)
 have hx:X*(1-y^2)=g-y^2:=div_mul_cancel₀ _ hd.ne'
 have hx0:0≤ X:=by
   have hg':=mix_lo (r:=y) (t:=1) (sq_nonneg z) (by grind_linarith -abstractProof)
   change _≤ g at hg'
   apply div_nonneg _ hd.le
   nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hg',hy,h1,mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hy')]
 have he:X^2=z^2+(y*(1-X))^2:=by
   apply mul_right_cancel₀ hd.ne'
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (X*(1-y^2)+g+y^2)*hx+hg
 have ha:=chord_tan hz hz' hc ht ht' hk hy hx0 he
 have hb:=div_mul_cancel₀ y (show 1+y ≠ 0 by positivity)
 change _≤ g
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-y^2)*ha+hx - t*(1-y)*hb
end HalfOrder
namespace HalfOrder
abbrev chord_scaled {z c t w r u:ℝ} (hz:0 < z) (hz':z≤1/10)
   (hc:0≤ c) (ht:0≤ t) (ht':t < 1) (hk:t^2+c^2=1)
   (hw:w^2=1-z^2) (hr:0≤ r) (hu:r≤ u) (hu':u≤1):
   let L:=chord z c t+w-1
   t*(r-r^2)+(1+L)*(u-u^2)+L*(u^2-r^2) ≤
     mix (z^2) r u+mix (z^2) u r-(r^2+u^2):=by
 intro L
 have htop:0≤1-t-L:=by
   have h:=chord_tan hz hz' hc ht ht' hk (y:=1) zero_le_one
     (X:=(1+z^2)/2) (by positivity) (by (clear * -;grobner -abstractProof))
   unfold L
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [h,hw,sq_nonneg (1-w),ht']
 obtain ⟨y,hy,hy',rfl⟩:∃ y:ℝ,0≤ y∧y≤1∧r=y*u:=by
   rcases (hr.trans hu).eq_or_lt with h|h
   · exact ⟨0,le_rfl,zero_le_one,by grind_linarith -abstractProof⟩
   exact ⟨r/u,by positivity,(div_le_one h).mpr hu,(div_mul_cancel₀ r h.ne').symm⟩
 have h0:=hr.trans hu
 have h1:=chord_unit hz hz' hc ht ht' hk hy hy'
 have h2:w+(1-w)*y^2≤ mix (z^2) 1 y:=by
   apply Real.le_sqrt_of_sq_le
   have hs:0≤1-y^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-y^2)*hw+mul_nonneg (mul_nonneg (sq_nonneg (1-w)) (sq_nonneg y)) hs
 rw [(mix_scale _ _ h0).1,(mix_scale _ _ h0).2]
 unfold L at *
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) u*h1+u*h2 +
   mul_nonneg (mul_nonneg (mul_nonneg htop (sq_nonneg y)) h0) (sub_nonneg.mpr hu')
end HalfOrder
namespace HalfOrder
abbrev bm_support {p r u k e f:ℝ} (hp:0≤ p) (hp':p≤1/100)
   (hr:0≤ r) (hu:r≤ u) (hu':u≤1) (he:0≤ e) (hf:f≤0) (hk:e+f≤ k):
   (199/50*e+4*f)*(p*(1-p))*(u^2-r^2) ≤
     k*bMix p r u+e/25*r^2*(1-r^2)+6/25*e*(u-u^2):=by
 obtain ⟨hl,hh⟩:=bMix_range hp hp' hr hu hu'
 have hh':=bMix_delta hp hp' hr hu hu'
 have hz:0≤1-p:=by grind_linarith -abstractProof
 have hd:=sub_nonneg.mpr (pow_le_pow_left₀ hr hu 2)
 have hd':=sub_nonneg.mpr (pow_le_pow_left₀ hr hu 6)
 have hb:0≤ bMix p r u:=le_trans (by positivity) hl
 have hf0:0≤ -f:=neg_nonneg.mpr hf
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) e*hh' + (-f)*hh+bMix p r u*hk
abbrev polar_pair {z c t w r u s k l m A B C e f:ℝ} (hz:0 < z) (hz':z≤1/10)
   (hc:0≤ c) (ht:0≤ t) (ht':t < 1) (hk:t^2+c^2=1)
   (hw:w^2=1-z^2) (hr:0≤ r) (hu:r≤ u) (hu':u≤1)
   (hs:0≤ s) (he:0≤ e) (hf:f≤0) (h₀:e+f≤ k)
   (hA:A≤ t-2/25*s*e) (ha:A*(1+6*s*l)≤ t-2/25*s*e+6*s*k)
   (hB:B≤ chord z c t+w-6/25*s*e) (hb:B*(1+6*s*m)≤ chord z c t+w-6/25*s*e+6*s*k)
   (hC:s*C≤ chord z c t+w-1+s*(199/50*e+4*f)*(z^2*(1-z^2))):
   A*hc8 s l r+B*hc8 s m u+s*C*(u^2-r^2) ≤
     hc8 s k (mix (z^2) r u)+hc8 s k (mix (z^2) u r):=by
 have hp:z^2≤1/100:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hr':=hu.trans hu'
 have h1:=hc8_scale hr hr' hA ha
 have h2:=hc8_scale (hr.trans hu) hu' hB hb
 have h3:=chord_scaled hz hz' hc ht ht' hk hw hr hu hu'
 have h4:=bm_support (sq_nonneg z) hp hr hu hu' he hf h₀
 have h5:=bump_pair (r:=r) (u:=u) (sq_nonneg z) (by grind_linarith -abstractProof)
 have h6:mix (z^2) r u^2+mix (z^2) u r^2= r^2+u^2:=by
   have h:0≤1-z^2:=by grind_linarith -abstractProof
   unfold mix
   rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; (clear * -;grobner -abstractProof)
 have hd:=sub_nonneg.mpr (pow_le_pow_left₀ hr hu 2)
 have h7:0≤ r*(2+r)*(1-r)^2:=by positivity
 have h8:=mul_nonneg (mul_nonneg hs he) h7
 let a:=mix (z^2) r u
 let b:=mix (z^2) u r
 change _≤ a-a^2+s*k*bump a+(b-b^2+s*k*bump b)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h1+h2+h3+s*h4-s*k*h5+h6+
   mul_le_mul_of_nonneg_left hC hd+h8/25
end HalfOrder
namespace HalfOrder
lemma kb_support {d r e h:ℝ} (hd:0 < d) (hd':d≤1/10)
   (hr:0≤ r) (hr':r≤1) (he:0≤ e) (hh:0≤ h) (hh':h≤ e*(9/25+5*d)):
   h*(nG d (nRoot d r)-r^2)+e/25*r^2*(1-r^2)≤ e*bump r:=by
 rcases le_total 0 (nG d (nRoot d r)-r^2) with hu|hu
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) e*extra_bump hd hd' hr hr' + mul_le_mul_of_nonneg_right hh' hu
 have hx:=pow_le_pow_of_le_one hr hr' (by decide:4≤8)
 have h0:0≤ r^2*(1-r^2):=mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (pow_le_one₀ hr hr'))
 unfold bump
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h*hu+e*hx+24/25*e*h0
abbrev aug_pair8 {d w s r u k c m A B C e f h:ℝ}
   (hd:0 < d) (hd':d≤1/10) (hw:w^2=1-d^2)
   (hr:0≤ r) (hu:r≤ u) (hu':u≤1)
   (hs:0≤ s) (hs':s=d+w-1)
   (he:0≤ e) (hf:f≤0) (hk:e+f≤ k)
   (hh:0≤ h) (hh':h≤ e*(9/25+5*d))
   (h0:-2*d*s*(A*c-h)≤(1-A)*(1-d)^2+6*s*f)
   (h1:2*s*(A*c-h)≤(1-A)*(1-d)^2+6*s*f)
   (hB:B≤1+s-6/25*s*e) (hb:B*(1+6*s*m)≤1+s-6/25*s*e+6*s*k)
   (hC:C≤1+(199/50*e+4*f)*(d^2*(1-d^2))):
   A*ngJ d (s*c) r+B*hc8 s m u+s*C*(u^2-r^2) ≤
     hc8 s k (mix (d^2) r u)+hc8 s k (mix (d^2) u r):=by
 have hr':=hu.trans hu'
 have hp:d^2≤1/100:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have h2:=k_point hd hd' hr hr' hs hf h0 h1
 have h3:=kb_support hd hd' hr hr' he hh hh'
 have h4:=hc8_scale (hr.trans hu) hu' hB hb
 have h5:=aug_bound hd.le (show 0≤ w by grind_linarith -abstractProof) hw hr hr' hu'
 have h6:=bm_support (sq_nonneg d) hp hr hu hu' he hf hk
 have h7:=bump_pair (r:=r) (u:=u) (sq_nonneg d) (by grind_linarith -abstractProof)
 have h8:mix (d^2) r u^2+mix (d^2) u r^2= r^2+u^2:=by
   have h:0≤1-d^2:=by grind_linarith -abstractProof
   unfold mix
   rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; (clear * -;grobner -abstractProof)
 have hh0:=sub_nonneg.mpr (pow_le_pow_left₀ hr hu 2)
 have h9:=mul_le_mul_of_nonneg_left hk (bump_span hr hr').1
 have h10:=mul_le_mul_of_nonneg_left hC hh0
 let a:=mix (d^2) r u
 let b:=mix (d^2) u r
 change _≤ a-a^2+s*k*bump a+(b-b^2+s*k*bump b)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h2+s*h3+h4+h5+s*h6-s*k*h7+h8+s*h9+s*h10+(u-r^2)*hs'
end HalfOrder
namespace Tangent
lemma support {a b z t c:ℝ} (ha:0≤ a) (hc:t^2+c^2=1)
   (hid:b^2+z^2= a^2):t*b+c*z≤ a:=by
 apply le_of_sq_le_sq _ ha
 calc
   _≤(t^2+c^2)*(b^2+z^2):=by linarith only [sq_nonneg (t*z-c*b)]
   _= a^2:=by rw [hc,hid,one_mul]
lemma tangent {y g z t c:ℝ} (hy:0≤ y) (hy1:y≤1) (hg:0≤ g)
   (ht:0≤ t) (hc:t^2+c^2=1) (h:g^2=(1-z^2)*y^2+z^2):
   y^2+(c*z-z^2*t/2)*(1-y^2)+t*y*(1-y)≤ g:=by
 have h0:(1-z^2)^2*y^2+(z*(1+g))^2=(g+z^2)^2:=by
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (z^2-1)*h
 have h1:=support (a:=g+z^2) (b:=(1-z^2)*y) (z:=z*(1+g))
   (by positivity) hc (by rw [mul_pow]; exact h0)
 have h2:0≤1-y^2:=by nlinarith only [hy,hy1]
 apply le_of_mul_le_mul_right _ (show 0 < 1+g by positivity)
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) mul_le_mul_of_nonneg_left h1 h2+(t/2*(1+g))*sq_nonneg (g-y)+(g*t/2-t*y+t/2-1)*h
end Tangent
namespace HalfOrder
abbrev sh_point {z r u t c:ℝ}
   (hz:0≤ z) (hz':z≤1/10) (hr:0≤ r) (hu:r≤ u) (hu':u≤1)
   (ht:0≤ t) (hc:t^2+c^2=1):
   t*(r-r^2)+(c*z-251/500*z^2*t-z^2)*(u^2-r^2) ≤
     mix (z^2) r u-(mix (z^2) r u)^2:=by
 have hp:0≤1-z^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have h0:=hr.trans hu
 obtain ⟨y,hy,hy',rfl⟩:∃ y:ℝ,0≤ y∧y≤1∧r=y*u:=by
   rcases h0.eq_or_lt with h|h
   · exact ⟨0,le_rfl,zero_le_one,by grind_linarith -abstractProof⟩
   exact ⟨r/u,by positivity,(div_le_one h).mpr hu,(div_mul_cancel₀ r h.ne').symm⟩
 have h1:mix (z^2) y 1^2=(1-z^2)*y^2+z^2:=by
   unfold mix;rw [one_pow,mul_one,Real.sq_sqrt (by positivity)]
 have h2:=Tangent.tangent hy hy' (Real.sqrt_nonneg _) ht hc h1
 have h3:(1-251/500*z^2)^2+z^2≤1:=by
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) (sq_nonneg z),sq_nonneg z]
 have h4:0≤1-t-(c*z-251/500*z^2*t):=by
   have hl:(t*(1-251/500*z^2)+c*z)^2≤1:=by
     linarith («discharger»:=by clear * -;grobner -abstractProof) only [sq_nonneg (t*z-c*(1-251/500*z^2)),
       show (t^2+c^2)*((1-251/500*z^2)^2+z^2)≤1 by rw [hc,one_mul];exact h3]
   nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hl]
 have h5:0≤1-y^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have h6:0≤ u-u^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 rcases le_total (c*z-251/500*z^2*t) 0 with hl|hl
 · have hu0:0≤ u^2-(y*u)^2:=sub_nonneg.mpr (pow_le_pow_left₀ hr hu 2)
   have hs:0≤1-t:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hc,sq_nonneg c]
   have h7:=mix_lo (r:=y*u) (t:=u) (sq_nonneg z) (by grind_linarith -abstractProof)
   have h8:mix (z^2) (y*u) u^2=(1-z^2)*(y*u)^2+z^2*u^2:=Real.sq_sqrt (by positivity)
   have h9:0≤ y*u-(y*u)^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hr,hu,hu']
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h7+h8+mul_le_mul_of_nonneg_right hl hu0+mul_nonneg hs h9+
     mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hu)
 change _≤ mix (z^2) y 1 at h2
 rw [(mix_scale _ _ h0).1]
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) u*h2+u^2*h1 +
   mul_nonneg (mul_nonneg (by positivity:0≤1/500*z^2*t) h5) h0 +
   mul_nonneg (mul_nonneg h4 (sq_nonneg y)) h6+mul_nonneg hl h6
end HalfOrder
namespace HalfOrder
namespace Packed.Four
def slot (β d l:ℝ):=5/(5+2*β)*(d+5/(5+7*β)*l)
lemma slot_id {β:ℝ} (hb:0 < β) (M c d l:ℝ):
   c*((5*M+2*(β*M))*(5*M+7*(β*M)))+5*M*(d*(5*M+7*(β*M))+5*M*l) =
   (c+slot β d l)*((5*M+2*(β*M))*(5*M+7*(β*M))):=by
 unfold slot
 have ha:0 < 5+2*β:=by positivity
 have hh:0 < 5+7*β:=by positivity
 field_simp
set_option maxHeartbeats 2000000 in
abbrev ev_ray {i j o r:ℝ}
   {y a v w q D C G E P d l h s i₀ j₀:Term}
   {b x u f t:ℝ} (hb:0 < b)
   (hy:y.ev i j o r=x*a.ev i j o r)
   (hv:v.ev i j o r=u*w.ev i j o r)
   (hq:q.ev i j o r=f*D.ev i j o r)
   (hf:f*(1-x^2)=b*(2*x+u*(1-x^2))):
   let L:=rayHom y a v w q D C G E P d l h s i₀ j₀
   let N:=2*x+u*(1-x^2)
   let S:=C.ev i j o r-6*G.ev i j o r+slot b (d.ev i j o r) (l.ev i j o r)
   let R:=C.ev i j o r+slot b (h.ev i j o r) (s.ev i j o r)
   let V:=loV (C.ev i j o r) S (G.ev i j o r+slot b (i₀.ev i j o r) (j₀.ev i j o r)) (E.ev i j o r) (P.ev i j o r) x f N t (t^7)
   let M:=(a.ev i j o r)^2*w.ev i j o r*N*D.ev i j o r
   L.1.ev i j o r+L.2.1.ev i j o r*t+L.2.2.ev i j o r*t^7 =
     (N*(1+x)*(R+f*u*(1+b)*C.ev i j o r)-(2*(1+x)+u*(1-x))*V)*
       ((a.ev i j o r)^10*(w.ev i j o r)^3*(D.ev i j o r)^2*
         ((5*M+2*(b*M))*(5*M+7*(b*M)))):=by
 intro L N S R V M
 let A:=a.ev i j o r
 let W:=w.ev i j o r
 let F:=D.ev i j o r
 have hN:2*(x*A)*A*W+u*W*(A^2-(x*A)^2)=A^2*W*N:=by unfold N;(clear * -;grobner -abstractProof)
 have hT:f*F*W*(A^2-(x*A)^2)=b*M:=by
   unfold M N A W F
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (D.ev i j o r)*(w.ev i j o r)*(a.ev i j o r)^2*hf
 clear_value N
 let Z:=(5*M+2*(b*M))*(5*M+7*(b*M))
 have hM:A^2*W*N*F=M:=rfl
 have hC (c:ℝ):c*(5*(A^2*W*N)*F+7*(b*M))=c*(5*M+7*(b*M)):=by
   rw [mul_assoc 5,hM]
 have ha:5*(A^2*W*N)*F=5*M:=by rw [mul_assoc,hM]
 have hZ:f*F*(u*W)*(M+b*M)=f*u*W*(1+b)*M*F:=by (clear * -;grobner -abstractProof)
 have hY:A+x*A=A*(1+x):=by (clear * -;grobner -abstractProof)
 have hJ:2*(A*(1+x))*W+u*W*(A-x*A)=A*W*(2*(1+x)+u*(1-x)):=by (clear * -;grobner -abstractProof)
 simp only [L,rayHom,ev_mul,ev_add,ev_pow,ev_sub,ev_lit 5,ev_lit 7,ev_lit 6,ev_lit 2,hy,hv,hq]
 norm_num
 unfold A W at hN ha hM hJ
 unfold A at hY
 unfold F at ha hM hZ
 unfold W at hZ hT
 unfold A F at hT
 simp only [hN,hT,ha,hM,hZ,hY,hJ,slot_id hb]
 unfold V loV S R
 dsimp only
 generalize 2*(1+x)+u*(1-x)= j0
 generalize (5*M+2*(b*M))*(5*M+7*(b*M))= z0
 unfold M
 grobner -abstractProof
end Packed.Four
namespace Packed.Four
lemma tangent7 {a t:ℝ} (ha:0≤ a) (ht:0≤ t):
   7*a^6*t-6*a^7≤ t^7:=by
 have h:0≤(t-a)^2*(t^5+2*a*t^4+3*a^2*t^3+4*a^3*t^2+5*a^4*t+6*a^5):=by positivity
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [h]
lemma corner7 {e f w a b t:ℝ} (ht:0≤ t) (ha:0≤ a) (hb:a < b)
   (hl:f+7*w*a^6≤0) (hr:0≤ f+7*w*b^6)
   (he:0≤7*(b^6-a^6)*e+6*(b^7-a^7)*f+42*a^6*b^6*(b-a)*w):
   0≤ e+f*t+w*t^7:=by
 have hu:0 < 7*(b^6-a^6):=by
   have:=sub_pos.mpr (pow_lt_pow_left₀ hb ha (by decide:(6:ℕ) ≠ 0))
   positivity
 apply nonneg_of_mul_nonneg_right _ hu
 have:0≤ -(f+7*w*a^6):=neg_nonneg.mpr hl
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) he+(f+7*w*b^6)*tangent7 ha ht +
   (-(f+7*w*a^6))*tangent7 (ha.trans hb.le) ht
abbrev verts7 {x y z u:ℝ} (hx:0≤ x) (hy:0≤ y) (hz:0≤ z) (hu:0≤ u)
   {p:Term × Term × Term} {t:ℝ} (ht:0≤ t) (ht':t≤1)
   (H:rayChecks p=true):
   0≤ p.1.ev x y z u+p.2.1.ev x y z u*t+p.2.2.ev x y z u*t^7:=by
 let e:=p.1.ev x y z u
 let f:=p.2.1.ev x y z u
 let w:=p.2.2.ev x y z u
 change 0≤ e+f*t+w*t^7
 have test {a b c:ℕ} (h:rayVertex p a b c= true):
     0≤ a*e+b*f+c*w:=Term.nonneg hx hy hz hu (quick_sound _ (bench_sound _ h))
 clear_value e f w
 simp only [rayChecks,Bool.and_eq_true] at H
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩:=H
 have he:0≤ e:=by simpa using test h0
 have he':0≤ e+f+w:=by simpa using test h10
 rcases le_total w 0 with hw|hw
 · have ht5:t^7≤ t:=pow_le_of_le_one ht ht' (by decide)
   have:0≤ -w:=neg_nonneg.mpr hw
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-t)*he+t*he'+(-w)*ht5
 rcases le_total 0 f with hf|hf
 · positivity
 have ha0:f+7*w*(0/1000)^6≤0:=by simpa
 rcases le_total 0 (f+7*w*(15/28)^6) with h|ha1
 · apply corner7 ht (by norm_num) (by norm_num) ha0 h
   have v:=test h1
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 rcases le_total 0 (f+7*w*(5/8)^6) with h|ha2
 · apply corner7 ht (by norm_num) (by norm_num) ha1 h
   have v:=test h2
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 rcases le_total 0 (f+7*w*(15/22)^6) with h|ha3
 · apply corner7 ht (by norm_num) (by norm_num) ha2 h
   have v:=test h3
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 rcases le_total 0 (f+7*w*(3/4)^6) with h|ha4
 · apply corner7 ht (by norm_num) (by norm_num) ha3 h
   have v:=test h4
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 rcases le_total 0 (f+7*w*(9/11)^6) with h|ha5
 · apply corner7 ht (by norm_num) (by norm_num) ha4 h
   have v:=test h5
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 rcases le_total 0 (f+7*w*(6/7)^6) with h|ha6
 · apply corner7 ht (by norm_num) (by norm_num) ha5 h
   have v:=test h6
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 rcases le_total 0 (f+7*w*(10/11)^6) with h|ha7
 · apply corner7 ht (by norm_num) (by norm_num) ha6 h
   have v:=test h7
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 rcases le_total 0 (f+7*w*(20/21)^6) with h|ha8
 · apply corner7 ht (by norm_num) (by norm_num) ha7 h
   have v:=test h8
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 rcases le_total 0 (f+7*w*(1/1)^6) with h|ha9
 · apply corner7 ht (by norm_num) (by norm_num) ha8 h
   have v:=test h9
   norm_num at v ⊢
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [v]
 have hw':0≤ -(f+7*w):=by norm_num at ha9; linarith («discharger»:=by clear * -;grobner -abstractProof) only [ha9]
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) he'+w*tangent7 zero_le_one ht+(-(f+7*w))*ht'
end Packed.Four
namespace Packed.Four
abbrev rayGood {hi:Bool} {p:Ray} {i:Seg} {bits n k:ℕ} {j:Seg} {u:ℝ}
   (hu:j.has u) (h:rayTest hi p i bits n k j=true):
   ∃ l:Seg,l.has u∧rayChecks (rayRep hi i l p)=true:=by
 induction n generalizing k j with
 | zero=>exact ⟨j,hu,h⟩
 | succ n ih=>
   rw [rayTest] at h
   split at h
   · obtain ⟨h₁,h₂⟩:=Bool.and_eq_true _ _ |>.mp h
     rcases Seg.split hu with a|b
     · exact ih a h₁
     · exact ih b h₂
   exact ⟨j,hu,h⟩
abbrev region_case {p:Ray} (hh:hRegion p= true)
   {x f:ℝ} (hx:0≤ x) (hx':x < 1) (hf:0≤ f):
   ∃ (b:Bool) (i j:Seg) (u:ℝ),i.has x∧j.has u∧
     rayChecks (rayRep b i j p)= true∧
     (if b then 0 < 1-u∧1=f*(1-u) else u=f):=by
 obtain ⟨b,u,h₁,h₂,h₃⟩:∃ (b:Bool) (u:ℝ),0≤ u∧u < 1∧(if b then 0 < 1-u∧1=f*(1-u) else u=f):=by
   rcases lt_or_ge f 1 with h|h
   · exact ⟨false,f,hf,h,rfl⟩
   have hf0:0 < f:=by grind_linarith -abstractProof
   have hu:0 < 1/f:=by positivity
   refine ⟨true,1-1/f,sub_nonneg.mpr ((div_le_one hf0).mpr h),sub_lt_self _ hu,?_⟩
   change 0 < 1-(1-1/f)∧1=f*(1-(1-1/f))
   rw [sub_sub_cancel]
   exact ⟨hu,by field_simp⟩
 have hu:Seg.has ⟨0,1⟩ u:=by simpa [Seg.has] using And.intro h₁ h₂
 have hc:hCases b p=true:=by
   obtain ⟨a,c⟩:=Bool.and_eq_true _ _ |>.mp hh
   cases b
   · exact a
   exact c
 obtain ⟨l,r⟩:=Bool.and_eq_true _ _ |>.mp hc
 rcases lt_or_ge (2*x) 1 with h|h
 · obtain ⟨j,hj,he⟩:=rayGood hu l
   exact ⟨b,⟨0,2⟩,j,u,by norm_num [Seg.has];constructor<;>grind_linarith -abstractProof,hj,he,h₃⟩
 obtain ⟨j,hj,he⟩:=rayGood hu r
 exact ⟨b,⟨1,2⟩,j,u,by norm_num [Seg.has];constructor<;>grind_linarith -abstractProof,hj,he,h₃⟩
end Packed.Four
namespace Packed.Four
set_option maxHeartbeats 600000 in
abbrev ray_sound {p:Ray} (hh:hRegion p= true)
   {b:ℝ} (hb:0 < b):
   Angular b p.c (p.c-6*(p.g:ℝ)+slot b p.d p.l) (p.g+slot b p.a p.b) p.e p.p (p.c+slot b p.r p.s):=by
 intro x u f t hx hx' hu hu' hf ht ht' N he
 obtain ⟨hi,i,j,m,hx0,hm0,hc,hif⟩:=region_case hh hx hx' hf
 obtain ⟨X,hX,hA,hY⟩:=Seg.repr hx0
 obtain ⟨Y,hY0,hB,hm⟩:=Seg.repr hm0
 let Z:=10*u/(1-10*u)
 have h1:0 < 1-10*u:=by grind_linarith -abstractProof
 have hZ:0≤ Z:=by unfold Z;positivity
 have hV:Z=u*(10*(1+Z)):=by unfold Z;field_simp;(clear * -;grobner -abstractProof)
 let Q:=if hi then j.den .Y else j.num .Y
 let D:=if hi then j.den .Y-j.num .Y else j.den .Y
 let W:=10*(1+Term.Z)
 have hQ:Q.ev X Y Z 0= f*D.ev X Y Z 0∧0 < D.ev X Y Z 0:=by
   unfold Q D
   have hj:(j.num .Y).ev X Y Z 0=m*((j.b:ℝ)*(1+Y)):=hm
   have ht0:(j.den .Y).ev X Y Z 0=(j.b:ℝ)*(1+Y):=by change (j.b:ℝ)*((↑(1:ℕ):ℝ)+Y)=_;norm_num
   cases hi
   · change m=f at hif
     subst m; simp only [Bool.false_eq_true,if_false,hj,ht0];exact ⟨trivial,hB⟩
   change 0 < 1-m∧1=f*(1-m) at hif
   have h:=mul_pos hif.1 hB
   simp only [if_true,ev_sub,ht0,hj]
   constructor
   · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (j.b:ℝ)*(1+Y)*hif.2
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [h]
 have hhW:Term.Z.ev X Y Z 0=u*W.ev X Y Z 0:=by
   change Z=u*((10:ℕ)*(↑(1:ℕ)+Z));norm_num; exact hV
 have hy:(i.num .X).ev X Y Z 0=x*(i.den .X).ev X Y Z 0:=by
   change (i.a:ℝ)+(i.a+1:ℕ)*X=x*(i.b*((↑(1:ℕ):ℝ)+X))
   norm_num at hY ⊢; exact hY
 have h:=verts7 hX hY0 hZ (le_refl (0:ℝ)) ht ht' hc
 unfold rayRep at h
 rw [ev_ray hb hy hhW hQ.1 he] at h
 simp only [ev_ti] at h
 rcases eq_or_ne N 0 with hz|hz
 · have hf0:f=0:=by
     have hf1:f*(1-x^2)=0:=by rw [he,hz,mul_zero]
     exact (mul_eq_zero.mp hf1).resolve_right (by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hx,hx'])
   rw [hz,hf0]; simp [loV]
 have hn:0 < N:=lt_of_le_of_ne (by
   have:0≤1-x^2:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hx,hx']
   unfold N; positivity) (Ne.symm hz)
 have ha:0 < (i.den .X).ev X Y Z 0:=by
   change 0 < (i.b:ℝ)*((↑(1:ℕ):ℝ)+X); norm_num; exact hA
 have hw:0 < W.ev X Y Z 0:=by change 0 < (↑(10:ℕ):ℝ)*(↑(1:ℕ)+Z);positivity
 have hd:=hQ.2
 apply sub_nonneg.mp
 exact nonneg_of_mul_nonneg_left h (by positivity)
end Packed.Four
namespace Packed.Four.Fr
def path (w:Table) (i j:ℕ) (s q:ℝ):=
 let y:=q-j
 let a:=val w i j 0 s
 let b:=val w i (j+1) 0 s
 let c:=val w i j 1 s*(1/8)
 let d:=val w i (j+1) 2 s*(1/8)
 a+y*(c+y*(3*(b-a)-2*c-d+y*(2*(a-b)+c+d)))
lemma spline_ev (p:At) (w:Table) (i j:ℕ) (s q:Fr):
   ev p (spline w i j s q)=path w i j (ev p s) (ev p q):=by
 simp only [spline,path,cubic,val,add_ev,sub_ev,mul_ev,rat_ev]
 norm_num
 refine congrArg₂ (· + ·) ?_ (congrArg (fun z:ℝ=>(ev p q-j)*z)
   (congrArg₂ (· + ·) ?_ (congrArg (fun z:ℝ=>(ev p q-j)*z)
     (congrArg₂ (· + ·) ?_ (congrArg (fun z:ℝ=>(ev p q-j)*z) ?_)))))
 all_goals (clear * -;grobner -abstractProof)
def coord (m:ℝ):=8*(1+m)
def pr (w:Table) (s m:ℝ) (i:ℕ):=
 path w i ⌊coord m⌋₊ s (coord m)
lemma pr_of (w:Table) {s m:ℝ} (i j:ℕ) (h:(j:ℝ)≤ coord m) (h':coord m≤ j+1):
   pr w s m i=path w i j s (coord m):=by
 unfold pr
 rcases h'.eq_or_lt with h'|h'
 · have e:coord m=((j+1:ℕ):ℝ):=by push_cast;exact h'
   rw [e,Nat.floor_natCast]
   simp [path];(clear * -;grobner -abstractProof)
 rw [Nat.floor_eq_iff (le_trans (by positivity) h) |>.mpr ⟨h,h'⟩]
lemma fees_ev (p:At) (s m:Fr) (i:ℕ):
   ev p (fees s m i)=rateAt (ev p s) (ev p m) i:=by
 rw [fees,mul_ev,rat_ev,rf_ev,rateAt];push_cast;rfl
def amt (w:Table) (s m x:ℝ) (i:ℕ):=
 pr w s m i-rateAt s m i*x
def bound (w:Table) (s m x:ℝ):=
 let p:=amt w s m x
 max (p 0) (max (p 1) (max (p 2) (max (p 3) (p 4))))
lemma bound_le {w:Table} {s m x t:ℝ} (h:∀ i < 5,amt w s m x i≤ t):
   bound w s m x≤ t:=
 max_le (h 0 (by decide)) (max_le (h 1 (by decide)) (max_le (h 2 (by decide))
   (max_le (h 3 (by decide)) (h 4 (by decide)))))
lemma amt_le {w:Table} {s m x:ℝ} {i:ℕ} (h:i < 5):
   amt w s m x i≤ bound w s m x:=by
 unfold bound
 interval_cases i<;>simp
lemma pr_le {w:Table} {s m x:ℝ}:pr w s m 0≤ bound w s m x:=by
 simpa [amt,rateAt,fee] using amt_le (w:=w) (s:=s) (m:=m) (x:=x) (i:=0) (by decide)
end Packed.Four.Fr
namespace Packed.Four.Fr
variable {t:Tile} {l r s:ℝ}
end Packed.Four.Fr
namespace Packed.Four.Fr
abbrev grid {u v s:ℝ} (hu:0≤ u) (hv:v≤16) (hl:u < v)
   (hs:0 < s) (hs':s < 19/200):
   ∃ i j:ℕ,∃ w:Bool,i≤ j∧j < 16∧(i=j→ w=false)∧
   (seed i j w).has u v s∧(i:ℝ)≤ u∧u < i+1∧(j:ℝ)≤ v∧v≤ j+1∧
   i+j+(if w then (1:ℝ) else 0)≤ u+v∧u+v≤ i+j+(if w then (2:ℝ) else 1) +
     (if i=j then (1:ℝ) else 0):=by
 let i:=⌊u⌋₊
 let j:=⌈v⌉₊-1
 have a:(i:ℝ)≤ u:=Nat.floor_le hu
 have b:u < i+1:=Nat.lt_floor_add_one _
 have e:(j:ℝ)+1=⌈v⌉₊:=by
   have:0 < ⌈v⌉₊:=Nat.ceil_pos.mpr (by grind_linarith -abstractProof)
   exact_mod_cast (show j+1=⌈v⌉₊ by unfold j;omega)
 have c:(j:ℝ) < v:=by linarith [Nat.ceil_lt_add_one (show 0≤ v by grind_linarith -abstractProof)]
 have d:v≤ j+1:=by rw [e]; exact Nat.le_ceil v
 have h:i≤ j:=by
   have hh:i < j+1:=by exact_mod_cast (show (i:ℝ) < j+1 by grind_linarith -abstractProof)
   omega
 have hj:j < 16:=by exact_mod_cast (show (j:ℝ) < 16 by grind_linarith -abstractProof)
 by_cases ht:i=j
 · rw [← ht] at hj c d
   refine ⟨i,i,false,le_rfl,hj,fun _=>rfl,?_,a,b,c.le,d,by simp;grind_linarith -abstractProof,by simp;grind_linarith -abstractProof⟩
   simp only [seed,Tile.has,if_true,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
   refine ⟨by decide,by decide,by grind_linarith -abstractProof,by grind_linarith -abstractProof,v-u,i+1-v,u-i,by grind_linarith -abstractProof,by grind_linarith -abstractProof,
     by grind_linarith -abstractProof,by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof)⟩
 rcases le_total (u+v) (i+j+1:ℝ) with h1|h1
 · refine ⟨i,j,false,h,hj,fun h=>(ht h).elim,?_,a,b,c.le,d,by simp;grind_linarith -abstractProof,by simp [ht];grind_linarith -abstractProof⟩
   simp only [seed,Tile.has,ht,if_false,Bool.false_eq_true,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
   refine ⟨by decide,by decide,by grind_linarith -abstractProof,by grind_linarith -abstractProof,v-j,i+j+1-u-v,u-i,by grind_linarith -abstractProof,by grind_linarith -abstractProof,
     by grind_linarith -abstractProof,by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof)⟩
 refine ⟨i,j,true,h,hj,fun h=>(ht h).elim,?_,a,b,c.le,d,by simp;grind_linarith -abstractProof,by simp [ht];grind_linarith -abstractProof⟩
 simp only [seed,Tile.has,ht,if_false,if_true,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
 refine ⟨by decide,by decide,by grind_linarith -abstractProof,by grind_linarith -abstractProof,i+1-u,u+v-i-j-1,j+1-v,by grind_linarith -abstractProof,by grind_linarith -abstractProof,
   by grind_linarith -abstractProof,by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof)⟩
end Packed.Four.Fr
namespace Packed.Four.Fr
lemma fromData_zero (a:ℕ→ ℕ) (s m:ℝ) (hm:|m|=1):
   bound (fromData a) s m 0≤0:=by
 apply bound_le
 intro i _
 rcases abs_eq (by norm_num:(0:ℝ)≤1) |>.mp hm with rfl|rfl <;>
   norm_num [amt,pr,path,coord,val,fromData]
lemma fromData_one (a:ℕ→ ℕ) (s x:ℝ):
   1≤ bound (fromData a) s 0 x:=by
 apply le_trans _ pr_le
 norm_num [pr,path,coord,val,fromData]
abbrev sh_grid {u v s:ℝ} (hu:0≤ u) (hv:v < 12) (hv':4≤ v) (hl:u≤ v)
   (hs:0 < s) (hs':s < 19/200):
   ∃ i j:ℕ,∃ w:Bool,i≤ j∧4≤ j∧j < 12∧(i=j→ w=false)∧
   (shSeed i j w).has u v s∧(i:ℝ)≤ u∧u≤ i+1∧(j:ℝ)≤ v∧v < j+1:=by
 let i:=⌊u⌋₊
 let j:=⌊v⌋₊
 have a:(i:ℝ)≤ u:=Nat.floor_le hu
 have b:u < i+1:=Nat.lt_floor_add_one _
 have c:(j:ℝ)≤ v:=Nat.floor_le (hu.trans hl)
 have d:v < j+1:=Nat.lt_floor_add_one _
 have h:i≤ j:=Nat.floor_mono hl
 have hj:j < 12:=by exact_mod_cast (show (j:ℝ) < 12 by grind_linarith -abstractProof)
 have hj':4≤ j:=by
   have:4 < j+1:=by exact_mod_cast (show (4:ℝ) < j+1 by grind_linarith -abstractProof)
   omega
 rcases le_or_gt (u-i) (v-j) with h₁|h₁
 · refine ⟨i,j,false,h,hj',hj,fun _=>rfl,?_,a,b.le,c,d⟩
   simp only [shSeed,Tile.has,Bool.false_eq_true,if_false,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
   refine ⟨by decide,by decide,by grind_linarith -abstractProof,by grind_linarith -abstractProof,j+1-v,u-i,v-j-(u-i),by grind_linarith -abstractProof,by grind_linarith -abstractProof,
     by grind_linarith -abstractProof,by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof)⟩
 refine ⟨i,j,true,h,hj',hj,?_,?_,a,b.le,c,d⟩
 · intro hh;rw [hh] at h₁;grind_linarith -abstractProof
 simp only [shSeed,Tile.has,if_true,Nat.cast_add,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
 refine ⟨by decide,by decide,by grind_linarith -abstractProof,by grind_linarith -abstractProof,i+1-u,v-j,u-i-(v-j),by grind_linarith -abstractProof,by grind_linarith -abstractProof,
   by grind_linarith -abstractProof,by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof),by (clear * -;grobner -abstractProof)⟩
end Packed.Four.Fr
abbrev pair_line {q h r j y v:ℝ} (hy:0≤ y) (hy':y≤ v)
   (h0:0≤ q) (h1:0≤ h+j*v) (h2:0≤ q*j-h*r):
   0≤ q+r*y∨0≤ h+j*y:=by
 by_cases h3:0≤ r
 · exact .inl (by positivity)
 by_cases h4:j≤0
 · exact .inr (by linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h1+mul_le_mul_of_nonpos_left hy' h4)
 by_cases h5:0≤ q+r*y
 · exact .inl h5
 right
 apply nonneg_of_mul_nonneg_left _ (show 0 < -r by grind_linarith -abstractProof)
 have hj:0 < j:=lt_of_not_ge h4
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h2+j*(le_of_not_ge h5)
abbrev leftPay {A B U V u v w d f g L a b c Z M N:ℝ}
   (ha:0≤ A) (hb:0≤ B) (hv:0≤ v) (hv':v≤ V)
   (hs:u+v≤ U) (hl:L-f*u≤ M) (hr:a-g*v≤ N) (ht:b-c*v≤ N)
   (hw:0≤ w+A*f)
   (h₀:0≤ Z+A*L-U*(w+A*f)+B*a)
   (h₁:0≤ Z+A*L-U*(w+A*f)+B*b+(w+A*f+d-B*c)*V)
   (h₂:0≤(Z+A*L-U*(w+A*f))*(g-c)+(a-b)*(w+A*f+d)+B*(b*g-a*c)):
   0≤ Z+A*M+B*N-w*u+d*v:=by
 have h:0≤(Z+A*L-U*(w+A*f)+B*a)*(w+A*f+d-B*c)-
     (Z+A*L-U*(w+A*f)+B*b)*(w+A*f+d-B*g):=by
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) B*h₂
 rcases pair_line hv hv' h₀ h₁ h with h3|h3
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h3+A*hl+B*hr+(w+A*f)*hs
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h3+A*hl+B*ht+(w+A*f)*hs
namespace Packed.Four.Fr
def IsBound (p:At) (f:Family) (u M:ℝ):=
 (∀ i < 5,(f i).atR p u≤ M)∧∃ i < 5,M=(f i).atR p u
abbrev lines_ok {p:At} {w:Table} {j:ℕ} {s q:Fr} {m:ℝ} (u:ℝ)
   (he:ev p q=coord m) (ha:(j:ℝ)≤ coord m) (hb:coord m≤ j+1):
   IsBound p (lines w j s q) u (bound w (ev p s) m u):=by
 have h (i:ℕ):(lines w j s q i).atR p u=amt w (ev p s) m u i:=by
   simp only [lines,Line.atR,spline_ev,fees_ev,sub_ev,mul_ev,rat_ev,num_ev 1,he,amt,pr_of w i j ha hb]
   rw [show coord m*(((1:ℤ):ℝ)/(8:ℕ))-((1:ℕ):ℝ)=m by unfold coord;push_cast;(clear * -;grobner -abstractProof)]
 refine ⟨fun i hi=>(h i).le.trans (amt_le hi),?_⟩
 simp only [h]
 unfold bound
 dsimp only
 repeat' first | rw [max_def]; split
               | exact ⟨0,by decide,rfl⟩ | exact ⟨1,by decide,rfl⟩ | exact ⟨2,by decide,rfl⟩
               | exact ⟨3,by decide,rfl⟩ | exact ⟨4,by decide,rfl⟩
abbrev pick_le {p:At} {f:Family} {u M:ℝ} (h:IsBound p f u M) (j:ℕ):
   (pick f j).atR p u≤ M:=by
 unfold pick;split
 · exact h.1 _ (by assumption)
 let t:ℝ:=((j/25%256:ℕ):ℝ)/256
 have ht:0≤ t:=by unfold t;positivity
 have ht':0≤1-t:=by
   have q:((j/25%256:ℕ):ℝ)≤256:=by exact_mod_cast (by omega:j/25%256≤256)
   unfold t;grind_linarith -abstractProof
 have h1:=h.1 (j%5) (by omega)
 have h2:=h.1 (j/5%5) (by omega)
 simp only [Line.atR,blend,add_ev,mul_ev,sub_ev,rat_ev] at *
 simp only [Int.cast_natCast];push_cast
 unfold t at *
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-((j/25%256:ℕ):ℝ)/256)*h1+(((j/25%256:ℕ):ℝ)/256)*h2
lemma le_goal {p:At} {f:Family} {x:Fr} {M:ℝ} {i:ℕ}
   (h:IsBound p f (ev p x) M) (hi:M=(f i).atR p (ev p x)) (j:ℕ):
   M≤ ev p (goal f x i j):=by
 have ha:=h.1 (j%5) (by omega)
 unfold goal
 dsimp only
 split
 · simp only [Line.atF,sub_ev,mul_ev];exact hi.le
 simp only [Line.atF,Line.atR,sub_ev,mul_ev,add_ev,rat_ev] at *
 rw [← hi]
 exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr ha))
def Sane (ck:Fr→ Bool):=∀ p:At,∀ a:Fr,ck a=true→ 0≤ ev p a
abbrev core_ok {ck:Fr→ Bool} (hc:Sane ck) {p:At} {A B U V w d Z:Fr} {l r:Line} {t:Option Line}
   {u v M N:ℝ} (hA:0≤ ev p A) (hB:0≤ ev p B)
   (hv:0≤ v) (hv':v≤ ev p V) (hs:u+v≤ ev p U)
   (hl:l.atR p u≤ M) (hr:r.atR p v≤ N) (ht:(t.getD r).atR p v≤ N)
   (h:payCore ck A B U V w d Z l r t= true):
   0≤ ev p Z+ev p A*M+ev p B*N-ev p w*u+ev p d*v:=by
 simp only [payCore,Bool.and_eq_true,Bool.or_eq_true] at h
 obtain ⟨⟨⟨ha,hb⟩,hd⟩,he⟩:=h
 have hh:=And.intro (hc p _ ha) (And.intro (hc p _ hb) (hc p _ hd))
 simp only [add_ev,mul_ev,sub_ev] at hh
 exact leftPay hA hB hv hv' hs hl hr ht hh.1 hh.2.1 hh.2.2 (by
   rcases he with he | he
   · cases t
     · simp
     contradiction
   have q:=hc p _ he
   simp only [add_ev,mul_ev,sub_ev] at q
   exact q)
end Packed.Four.Fr
namespace Packed.Four.Fr
lemma second_le {p:At} {F:Family} {u M:ℝ} (h:IsBound p F u M) (r t:ℕ):
   ((second F r t).getD (pick F r)).atR p u≤ M:=by
 unfold second;split<;>apply pick_le h
def Policy.holds (p:At) (a:Policy) (M X Y u v:ℝ):=
 2*ev p a.V*M≤ ev p a.Z+ev p a.A*X+ev p a.B*Y-ev p a.w*u+ev p a.d*v
set_option maxHeartbeats 800000 in
abbrev bills_ok {ck:Fr→ Bool} (hc:Sane ck) {a:Policy} {p:At} {M L R:Family}
   {x l r:Fr} {k:ℕ} {m X Y u v:ℝ}
   (hm:IsBound p M (ev p x) m) (hl:IsBound p L u X) (hr:IsBound p R v Y)
   (ha:0≤ ev p a.A) (hb:0≤ ev p a.B) (hV:0≤ ev p a.V)
   (hu:0≤ u) (hv:0≤ v) (hs:u+v≤2*ev p x)
   (hu':u≤1+ev p l) (hv':v≤1-ev p r)
   (h:a.bills ck M L R x l r k ≠ 0):a.holds p m X Y u v:=by
 obtain ⟨i,hi,hmi⟩:=hm.2
 suffices ∀ q,contest ck a M L R x l r q=true→ a.holds p m X Y u v by
   unfold Policy.bills at h
   dsimp only at h
   split at h
   next h'=>exact this _ h'
   contradiction
 intro q h0
 unfold contest at h0
 have H:a.holds p m X Y u v:=by
   have hi':=List.all_eq_true.mp h0 i (List.mem_range.mpr hi)
   let f:=q i
   have h:m=(M f.ref).atR p (ev p x)∧a.apply ck M L R x l r f.ref (q f.ref)=true:=by
     by_cases he:i=f.ref
     · rw [← he]
       refine ⟨hmi,?_⟩
       simpa only [← show i=(q i).ref from he,beq_self_eq_true,if_true] using hi'
     have he':¬ (i==(q i).ref)=true:=fun e=>he (beq_iff_eq.mp e)
     simp only [if_neg he',Bool.and_eq_true,decide_eq_true_eq] at hi'
     obtain ⟨⟨h2,hf⟩,h1⟩:=hi'
     refine ⟨le_antisymm ?_ (hm.1 _ h2),?_⟩
     · rw [hmi]
       have H:=hc p _ h1
       simp only [Line.atF,sub_ev,mul_ev] at H
       exact sub_nonneg.mp H
     have hu1:=List.all_eq_true.mp h0 _ (List.mem_range.mpr h2)
     simpa only [show (q (q i).ref).ref=(q i).ref from beq_iff_eq.mp hf,beq_self_eq_true,if_true] using hu1
   obtain ⟨hj,h3⟩:=h
   let b:=q f.ref
   change a.apply ck M L R x l r f.ref b=true at h3
   have hg:=le_goal hm hj b.j
   have hUV:u+v≤ ev p (2*x):=by rw [mul_ev,num_ev 2];push_cast;exact hs
   unfold Policy.holds
   unfold Policy.apply at h3
   dsimp only at h3
   by_cases hflip:b.flip=true
   · rw [if_pos hflip] at h3
     have hu1:u≤ ev p (if b.cap then 1+l else 2*x):=by
       split
       · rw [add_ev,num_ev 1];push_cast;exact hu'
       grind_linarith -abstractProof
     have H:=core_ok hc hb ha hu hu1 (by rw [add_comm];exact hUV:v+u≤ ev p (2*x))
       (pick_le hr _) (pick_le hl _) (second_le hl _ _) h3
     simp only [sub_ev,mul_ev,num_ev 2,num_ev 0] at H
     push_cast at H
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) H+2*ev p a.V*hg
   rw [if_neg hflip] at h3
   have hv1:v≤ ev p (if b.cap then 1-r else 2*x):=by
     split
     · rw [sub_ev,num_ev 1];push_cast;exact hv'
     grind_linarith -abstractProof
   have H:=core_ok hc ha hb hv hv1 hUV (pick_le hl _) (pick_le hr _) (second_le hr _ _) h3
   simp only [sub_ev,mul_ev,num_ev 2] at H
   push_cast at H
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) H+2*ev p a.V*hg
 exact H
end Packed.Four.Fr
namespace Packed.Four.Fr
set_option maxHeartbeats 1400000 in
abbrev wing_ok {s h:Fr} {p:At} {a b:Ray}
   (ha:hRegion a= true) (hb:hRegion b= true)
   (hs:0 < ev p s) (hs':ev p s≤19/200) (hh:0 < ev p h):
   (wing s h a b).Ok p (ev p h / ev p s):=by
 let x:=ev p s
 let y:=ev p h
 let z:=5*x
 let t:=z+7*y
 let q:=(z+2*y)*t
 have hq:0≤ q:=by unfold q t z x y;positivity
 have ht:0 < y/x:=by unfold x y;positivity
 have H:=(ray_sound ha ht).combine (ray_sound hb ht)
   (show 0≤(1-10*x)*q from mul_nonneg (by unfold x;grind_linarith -abstractProof) hq)
   (show 0≤10*x*q from mul_nonneg (by unfold x;positivity) hq)
 have e (c d l:ℝ):(c+slot (y/x) d l)*q=c*q+z*(d*t+z*l):=by
   have he:=slot_id ht x c d l
   rw [div_mul_cancel₀ y hs.ne'] at he
   exact he.symm
 unfold Jet.Ok wing
 simp only [add_ev,sub_ev,mul_ev,num_ev 2,num_ev 5,num_ev 6,num_ev 7,rat_ev]
 norm_num
 have e' (d l:ℝ):slot (y/x) d l*q=z*(d*t+z*l):=by simpa using e 0 d l
 simp only [show 5*ev p s=z from rfl,show z+7*ev p h=t from rfl,
   show (z+2*ev p h)*t=q from rfl]
 unfold x y at e' H
 clear e hq
 clear_value q t z
 convert H using 1
 · (clear * -;grobner -abstractProof)
 · linear_combination (10*ev p s-1)*e' a.d a.l - (10*ev p s)*e' b.d b.l
 · linear_combination (10*ev p s-1)*e' a.a a.b - (10*ev p s)*e' b.a b.b
 · (clear * -;grobner -abstractProof)
 · (clear * -;grobner -abstractProof)
 · linear_combination (10*ev p s-1)*e' a.r a.s - (10*ev p s)*e' b.r b.s
end Packed.Four.Fr
namespace Packed.Four.Fr
set_option maxHeartbeats 1600000 in
abbrev gate_valid {p:At} {m x s H:Fr} {z:ℝ} {j l:Jet} {ck:Fr→ Bool}
   (hck:Sound ck)
   (hz:0 < z) (hz':z≤1/10) (hs:0 < ev p s)
   (he:z^2*(1-z^2)=ev p s^2*(1+ev p s/2)^2)
   (hH:0 < ev p H)
   (hj:j.Ok p (ev p H/ev p s)) (hl:l.Ok p (ev p H/ev p s))
   (hp:allPos ck ((gate m x s H j l).rest m x s H)=true):
   ((gate m x s H j l).cast s H).valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 let g:=gate m x s H j l
 have q:∀ a ∈ g.rest m x s H,0≤ ev p a:=by
   exact fun a h=>hck p a (List.all_eq_true.mp hp a h)
 simp only [Gate.rest,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true] at q
 obtain ⟨hw,hW,hV,hC,hA,hB,h₄,h₅,h₆,h₇⟩:=q
 have hv:0 < ev p g.V:=by
   rw [sub_ev,mul_ev,rat_ev,pow_ev] at hV
   exact lt_of_lt_of_le (by positivity) (sub_nonneg.mp hV)
 let zd:=fun a:Jet=>ev p a.g-ev p s*ev p a.d*ev p (rk s (m+x))
 let zr:=fun a:Jet=>ev p a.r+(1+ev p s/2)^2*ev p H*(ev p s+ev p H)*ev p a.c
 have hj':j.Ok p (ev p H*1/ev p s):=by simpa using hj
 have hl':l.Ok p (ev p H*1/ev p s):=by simpa using hl
 obtain ⟨h0,h1,h2⟩:=sect (s:=ev p s) (H:=ev p H) (x:=1)
   (u:=ev p (rk s (m+x))) (D:=ev p (rk s (m+x))-ev p (rk s m))
   (w:=ev p g.w) (W:=ev p g.W) (V:=ev p g.V) (t:=zd j) (T:=zd l) (q:=zr j) (Q:=zr l)
   hj' hl' rfl rfl (by simp [zr]) (by simp [zr])
   (by simp only [g,gate,sub_ev,mul_ev,add_ev,pow_ev,rat_ev,num_ev 1,num_ev 2,zd,zr];push_cast;(clear * -;grobner -abstractProof))
   (by simp only [g,gate,sub_ev,mul_ev,add_ev,pow_ev,rat_ev,num_ev 1,num_ev 2,zd,zr];push_cast;(clear * -;grobner -abstractProof))
   (by simp only [g,gate,sub_ev,mul_ev,add_ev,pow_ev,rat_ev,num_ev 1,zd,zr];push_cast;(clear * -;grobner -abstractProof))
   hw hW
 have hC':ev p g.C=ev p g.W*ev p j.c+ev p g.w*ev p l.c:=by
   change ev p (g.W*j.c+g.w*l.c)=_
   rw [add_ev,mul_ev,mul_ev]
 have hd':ev p g.d=ev p g.W*ev p j.d+ev p g.w*ev p l.d:=by
   change ev p (g.W*j.d+g.w*l.d)=_
   rw [add_ev,mul_ev,mul_ev]
 have hE':ev p g.E=ev p g.W*ev p j.e+ev p g.w*ev p l.e:=by
   change ev p (g.W*j.e+g.w*l.e)=_
   rw [add_ev,mul_ev,mul_ev]
 have hF':ev p g.F=ev p g.W*ev p j.f+ev p g.w*ev p l.f:=by
   change ev p (g.W*j.f+g.w*l.f)=_
   rw [add_ev,mul_ev,mul_ev]
 simp only [sub_ev,mul_ev,add_ev,pow_ev,rat_ev,num_ev 1,num_ev 2,num_ev 4,num_ev 6,hC',hd',hE',hF'] at hC h₄ h₅ h₆ h₇
 refine ⟨hv,hA,hB,?_⟩
 intro y t hy hyt ht
 change ev p (g.V-(H*g.C+s*g.d))/ev p g.V*_+
   ev p (g.V+s*g.d)/ev p g.V*_+ev p s*(ev p g.C/ev p g.V)*_≤ _
 push_cast at h₄ h₅ h₆ h₇
 rw [hC',show (ev p g.W*ev p j.c+ev p g.w*ev p l.c)/ev p g.V=
   1/ev p g.V*(ev p g.W*ev p j.c+ev p g.w*ev p l.c) by (clear * -;grobner -abstractProof)]
 refine sec8 (H:=ev p H) (x:=1) hz hz' hs he zero_lt_one hH
   (by rw [one_mul]) (by rw [one_pow,one_mul]) (by rw [one_mul]) h0 hC hv h1 ?_ ?_
   (sub_nonneg.mp h₄) ?_ ?_ ?_ h2.le hy hyt ht
 · simp only [sub_ev,add_ev,mul_ev,hC',hd',mul_one,one_mul]
 · simp only [add_ev,mul_ev,hd',mul_one]
 · exact sub_nonneg.mp h₅
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₆
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₇
end Packed.Four.Fr
def eu (s:ℝ):=1/2+s/2+9/10*s^2
def el (s:ℝ):=1/2+s/2+3/4*s^2
abbrev zeta_env {z w s:ℝ} (hz:0 < z) (hd:z≤1/10)
   (hw:0≤ w) (he:w^2=1-z^2) (hs:s=z+w-1):
   0 < s∧s≤19/200∧el s*s^2≤ z-s∧z-s≤ eu s*s^2∧
   z^2=s^2/2+(1+s)*(z-s)∧z^2*(1-z^2)=s^2*(1+s/2)^2:=by
 have h1:w≤1:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have h2:(1-w)*(1+w)=z^2:=by grind_linarith -abstractProof
 have ha:0 < s:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 have hb:s≤19/200:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) [sq_nonneg (1-w)]
 have hc:0≤ z-s:=by grind_linarith -abstractProof
 have hd':z-s≤1/10:=by grind_linarith -abstractProof
 have hzero:(z-s)*(1-s-(z-s))=s^2/2:=by rw [hs];linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) -he/2
 have hpow (n:ℕ):s^n≤(19/200:ℝ)^n:=pow_le_pow_left₀ ha.le hb _
 refine ⟨ha,hb,?_,?_,?_,?_⟩
 · have h:el s*s^2*(1-s-el s*s^2)≤ s^2/2:=by
     unfold el
     have hpos:0≤ s^5*(5/4+s+3/4*s^2+9/16*s^3):=by positivity
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hpos
   apply le_of_mul_le_mul_right _ (show 0 < 1-s-el s*s^2-(z-s) by
     unfold el; linarith («discharger»:=by clear * -;grobner -abstractProof) only [hb,hd',hpow 2,hpow 3,hpow 4])
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h - hzero
 · have h:s^2/2≤ eu s*s^2*(1-s-eu s*s^2):=by
     unfold eu
     have hu:0≤3/20-7/5*s-23/20*s^2-9/10*s^3-81/100*s^4:=by
       linarith («discharger»:=by clear * -;grobner -abstractProof) only [hb,hpow 2,hpow 3,hpow 4]
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) s^4*hu
   apply le_of_mul_le_mul_right _ (show 0 < 1-s-eu s*s^2-(z-s) by
     unfold eu;linarith («discharger»:=by clear * -;grobner -abstractProof) only [hb,hd',hpow 2,hpow 3,hpow 4])
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h+hzero
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) -hzero
 · have hx:s*(1+s/2)=z*w:=by rw [hs];linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) he/2
   rw [← he,← mul_pow,← mul_pow,hx]
def pu (s:ℝ):=s/2+(1+s)*eu s*s
def zu (s:ℝ):=1+s*el s
abbrev cert_shade {s z u a l S P r b:ℝ}
   (hs:0 < s) (hpu:z^2≤ s*pu s) (hzu:s*zu s≤ z)
   (ha:0≤ a) (hl:1≤ l) (hu:0≤ u)
   (hr:0≤ r) (hb:b=2*l*zu s*u)
   (he:r=0∨r≤ P-251/250*pu s*l*u)
   (hc:(l*S+2*a*l*pu s*u)^2≤ a^2*(r^2+b^2)):
   ∃ t c:ℝ,0≤ t∧t^2+c^2=1∧
     l*s*S≤ a*(t*s*P+2*l*(c*z-251/500*z^2*t-z^2)*u):=by
 have hl':0 < l:=by grind_linarith -abstractProof
 have hb':0≤ b:=by rw [hb];unfold zu el; positivity
 let R:=Real.sqrt (r^2+b^2)
 have hR:R^2=r^2+b^2:=Real.sq_sqrt (by positivity)
 have hR':0≤ R:=Real.sqrt_nonneg _
 have hh:l*S+2*a*l*pu s*u≤ a*R:=by
   apply le_of_sq_le_sq _ (by positivity)
   rw [mul_pow,hR]; exact hc
 obtain ⟨t,c,ht,hc',hp,hd,ht0⟩:∃ t c:ℝ,0≤ t∧0≤ c∧t^2+c^2=1∧
     t*r+c*b=R∧(r=0→ t=0):=by
   rcases hR'.eq_or_lt with h|h
   · refine ⟨0,1,le_rfl,zero_le_one,by norm_num,?_,fun _=>rfl⟩
     nlinarith («discharger»:=by clear * -;grobner -abstractProof)
   exact ⟨r/R,b/R,by positivity,by positivity,by field_simp;grind_linarith -abstractProof,
     by field_simp;grind_linarith -abstractProof,fun he=>by rw [he,zero_div]⟩
 have ht1:t*r≤ t*(P-251/250*pu s*l*u):=by
   rcases he with h|h
   · simp [ht0 h]
   exact mul_le_mul_of_nonneg_left h ht
 refine ⟨t,c,ht,hp,?_⟩
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) s*hh-a*s*hd+a*s*ht1+a*s*c*hb+
   2*a*l*u*c*hzu+(2*a*l*u*(1+251/500*t))*hpu
namespace Packed.Four.Fr
lemma zen {s z:ℝ} (hs:0 < s) (hs':s≤19/200) (h:el s*s^2≤ z-s)
   (h':z-s≤ eu s*s^2):s+s^2/2≤ z∧z≤ s+56/100*s^2∧s+56/100*s^2≤1:=by
 have h₀:s^2≤(19/200:ℝ)^2:=pow_le_pow_left₀ hs.le hs' 2
 have h1:1/2≤ el s:=by unfold el;linarith («discharger»:=by clear * -;grobner -abstractProof) [sq_nonneg s]
 have h2:eu s≤56/100:=by unfold eu;grind_linarith -abstractProof
 constructor
 · linarith («discharger»:=by clear * -;grobner -abstractProof) only [h,mul_le_mul_of_nonneg_right h1 (sq_nonneg s)]
 constructor
 · linarith («discharger»:=by clear * -;grobner -abstractProof) only [h',mul_le_mul_of_nonneg_right h2 (sq_nonneg s)]
 grind_linarith -abstractProof
lemma between {l r t:ℝ} (hl:l≤ t) (hr:t≤ r):
   ∃ a b:ℝ,0≤ a∧0≤ b∧a+b=1∧a*l+b*r=t:=by
 rcases (hl.trans hr).eq_or_lt with h|h
 · exact ⟨1,0,by norm_num,le_rfl,by norm_num,by grind_linarith -abstractProof⟩
 refine ⟨(r-t)/(r-l),(t-l)/(r-l),div_nonneg (by grind_linarith -abstractProof) (by grind_linarith -abstractProof),
   div_nonneg (by grind_linarith -abstractProof) (by grind_linarith -abstractProof),?_,?_⟩<;>field_simp<;>(clear * -;grobner -abstractProof)
lemma affP {a b x y z:ℝ} (h:a+b=1) (h':a*x+b*y=z) (A B C:ℝ):
   a*(A*(B+10*x*C)/1000000)+b*(A*(B+10*y*C)/1000000)=A*(B+10*z*C)/1000000:=by
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) A*B/1000000*h+A*C/100000*h'
set_option maxHeartbeats 1000000 in
abbrev auxGain {s z l k r A B C e f h M R u v:ℝ}
   (hz:0 < z) (hz':z≤1/10) (hs:0 < s)
   (hw:v^2=1-z^2) (he:s=z+v-1) (hid:z^2*(1-z^2)=s^2*(1+s/2)^2)
   (hz1:s+s^2/2≤ z) (hz2:z≤ u) (hu:u≤1)
   (_ha:0≤ A) (ha':A≤1)
   (hn:0≤ e) (hf:f≤0) (hk:e+f≤ k) (hh:0≤ h) (hh':h≤ e*(9/25+5*(s+s^2/2)))
   (h0:0≤(1-A)*(1-u)^2+6*s*f)
   (hb:B≤1+s-6/25*s*e) (hb':B*(1+6*s*r)≤1+s-6/25*s*e+6*s*k)
   (hc:C≤1+(199/50*e+4*f)*s^2*(1+1/2*s)^2)
   (hp:∀ t,t=s+s^2/2∨t=u →
     2*s*(A*kT t l-h)≤(1-A)*(1-u)^2+6*s*f∧
     -2*u*s*(A*kT t l)≤(1-A)*(1-u)^2+6*s*f∧
     M≤ B*R+A*kP t l):
   M≤ B*R+A*kP z l∧∀ y t,0≤ y→ y≤ t→ t≤1 →
   A*kM z s l y+B*hc8 s r t+s*C*(t^2-y^2) ≤
     hc8 s k (mix (z^2) y t)+hc8 s k (mix (z^2) t y):=by
 obtain ⟨a,b,ha0,hb0,hab,hab'⟩:=between hz1 hz2
 obtain ⟨h₁,h₂,h₃⟩:=hp _ (.inl rfl)
 obtain ⟨h₄,h₅,h₆⟩:=hp _ (.inr rfl)
 have hP:a*kP (s+s^2/2) l+b*kP u l=kP z l:=by
   unfold kP
   exact affP hab hab' _ _ _
 have hT:a*kT (s+s^2/2) l+b*kT u l=kT z l:=by
   unfold kT kQ;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1/8+33/40*l)*hab-39/50*l*hab'
 have hq:(1-A)*(1-u)^2+6*s*f≤(1-A)*(1-z)^2+6*s*f:=by
   gcongr
 have hL:-2*u*s*(A*kT z l)≤(1-A)*(1-u)^2+6*s*f:=by
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) a*h₂+b*h₅+((1-A)*(1-u)^2+6*s*f)*hab+2*u*s*A*hT
 have hU:2*s*(A*kT z l-h)≤(1-A)*(1-u)^2+6*s*f:=by
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) a*h₁+b*h₄+((1-A)*(1-u)^2+6*s*f+2*s*h)*hab-2*s*A*hT
 let g:=min h (max 0 (A*kT z l))
 have hg:0≤ g:=le_min hh (le_max_left _ _)
 refine ⟨?_,fun y t hy ht ht'=>aug_pair8 hz hz' hw hy ht ht' hs.le he hn hf hk hg ?_ ?_ ?_ hb hb' ?_⟩
 · linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) a*h₃+b*h₆+(B*R-M)*hab+A*hP
 · exact (min_le_left _ _).trans (hh'.trans (by gcongr))
 · apply le_trans _ hq
   by_cases h1:A*kT z l≤0
   · rw [show g=0 by simp [g,max_eq_left h1,min_eq_right hh],sub_zero]
     linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hL+2*s*(u-z)*h1
   have hr:g≤ A*kT z l:=min_le_of_right_le (max_le (le_of_not_ge h1) le_rfl)
   exact (mul_nonpos_of_nonpos_of_nonneg (by nlinarith («discharger»:=by clear * -;grobner -abstractProof)) (sub_nonneg.mpr hr)).trans h0
 · apply le_trans _ hq
   rcases le_total h (max 0 (A*kT z l)) with ht|ht
   · rwa [show g=h from min_eq_left ht]
   have hr:A*kT z l≤ g:=le_min ((le_max_right _ _).trans ht) (le_max_right _ _)
   exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hr)).trans h0
 · rw [hid];linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hc
end Packed.Four.Fr
namespace Packed.Four.Fr
lemma trig_ev (p:At) (z l:Fr):ev p (trig z l)=kT (ev p z) (ev p l):=by
 simp only [trig,mul_ev,add_ev,sub_ev,rat_ev,kT,kQ]
 norm_num
lemma prof_ev (p:At) (z l:Fr):ev p (prof z l)=kP (ev p z) (ev p l):=by
 simp only [prof,mul_ev,add_ev,sub_ev,rat_ev,pow_ev,kP,num_ev 1,num_ev 412337,num_ev 136987,
   num_ev 12825,num_ev 50962,num_ev 32664,num_ev 10,num_ev 0,num_ev 39000,num_ev 100313,
   num_ev 31415,num_ev 44741,num_ev 23147]
 push_cast;(clear * -;grobner -abstractProof)
lemma zL_ev (p:At) (s:Fr):ev p (zL s)=ev p s+(ev p s)^2/2:=by
 rw [zL,add_ev,mul_ev,rat_ev,pow_ev]
 push_cast;(clear * -;grobner -abstractProof)
lemma zU_ev (p:At) (s:Fr):ev p (zU s)=ev p s+56/100*(ev p s)^2:=by
 rw [zU,add_ev,mul_ev,rat_ev,pow_ev]
 norm_num
set_option maxHeartbeats 2000000 in
abbrev Aux.sound {u:Aux} {ck:Fr→ Bool} {p:At} {s m x R:Fr} {M:Family}
   {z v P:ℝ} (hck:Sound ck) (hz:0 < z) (hz':z≤1/10)
   (hv:0≤ v) (hw:v^2=1-z^2) (he:ev p s=z+v-1)
   (hP:IsBound p M (ev p x) P) (h:u.test ck s m x M R=true):
   let A:=ev p u.a/ev p u.v
   let B:=ev p u.b/ev p u.w
   let C:=ev p u.c
   0≤ A∧0≤ B∧2*P≤ A*kP z (ev p (m-x))+B*ev p R+2*C*ev p x∧
   ∀ y t,0≤ y→ y≤ t→ t≤1 →
   A*kM z (ev p s) (ev p (m-x)) y+B*hc8 (ev p s) (ev p (rk s (m+x))) t+ev p s*C*(t^2-y^2) ≤
     hc8 (ev p s) (ev p (rk s m)) (mix (z^2) y t)+hc8 (ev p s) (ev p (rk s m)) (mix (z^2) t y):=by
 intro A B C
 obtain ⟨hs,hs',hz1,hz2,_,hi⟩:=zeta_env hz hz' hv hw he
 obtain ⟨hl,hu,hu'⟩:=zen hs hs' hz1 hz2
 rw [← zU_ev p s] at hu hu'
 obtain ⟨i,hi',hP'⟩:=hP.2
 unfold Aux.test at h
 dsimp only at h
 rw [Bool.and_eq_true] at h
 obtain ⟨h,h'⟩:=h
 simp only [allPos,List.all_eq_true,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
   forall_const,and_true] at h
 obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩:=h
 have H:=And.intro (hck p _ h1) (And.intro (hck p _ h2) (And.intro (hck p _ h3)
   (And.intro (hck p _ h4) (And.intro (hck p _ h5) (And.intro (hck p _ h6)
   (And.intro (hck p _ h7) (And.intro (hck p _ h8) (And.intro (hck p _ h9)
   (And.intro (hck p _ h10) (And.intro (hck p _ h11) (And.intro (hck p _ h12)
   (And.intro (hck p _ h13) (hck p _ h14)))))))))))))
 simp only [zL_ev,sub_ev,add_ev,pow_ev,mul_ev,rat_ev,num_ev 0,num_ev 1,num_ev 4,num_ev 5,num_ev 6] at H
 push_cast at H
 obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14⟩:=H
 have hV:0 < ev p u.v:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [q1]
 have hW:0 < ev p u.w:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [q4]
 have ha:0≤ A:=div_nonneg q2 hV.le
 have hb:0≤ B:=div_nonneg q5 hW.le
 have h0:2*P-2*C*ev p x≤ B*ev p R+A*kP z (ev p (m-x))∧
   ∀ y t,0≤ y→ y≤ t→ t≤1 →
   A*kM z (ev p s) (ev p (m-x)) y+B*hc8 (ev p s) (ev p (rk s (m+x))) t+ev p s*C*(t^2-y^2) ≤
     hc8 (ev p s) (ev p (rk s m)) (mix (z^2) y t)+hc8 (ev p s) (ev p (rk s m)) (mix (z^2) t y):=by
   refine auxGain (r:=ev p (rk s (m+x))) (k:=ev p (rk s m)) (h:=ev p u.h)
     (C:=C) hz hz' hs hw he hi hl hu hu' ha ((div_le_one hV).mpr (sub_nonneg.mp q3))
     q6 (by linarith («discharger»:=by clear * -;grobner -abstractProof) only [q7]) (sub_nonneg.mp q8) q9 (sub_nonneg.mp q10) ?_ ?_ ?_ (sub_nonneg.mp q14) ?_
   · unfold A;field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) q11
   · exact (div_le_iff₀ hW).mpr (sub_nonneg.mp q12)
   · unfold B;rw [div_mul_eq_mul_div];exact (div_le_iff₀ hW).mpr (sub_nonneg.mp q13)
   intro t ht
   obtain ⟨r,hr,rfl⟩:∃ r ∈ [zL s,zU s],ev p r=t:=by
     rcases ht with rfl | rfl
     · exact ⟨zL s,by simp,zL_ev p s⟩
     exact ⟨zU s,by simp,rfl⟩
   have hq:=List.all_eq_true.mp h' r hr
   simp only [Bool.and_eq_true] at hq
   have hh:=And.intro (hck p _ hq.1.1) (And.intro (hck p _ hq.1.2)
     (hck p _ (List.all_eq_true.mp hq.2 i (List.mem_range.mpr hi'))))
   simp only [trig_ev,prof_ev,Line.atF,sub_ev,add_ev,pow_ev,mul_ev,num_ev 1,num_ev 2,num_ev 6] at hh
   push_cast at hh
   simp only [sub_ev]
   refine ⟨?_,?_,?_⟩
   · unfold A;field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hh.1
   · unfold A;field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hh.2.1
   · rw [hP'];unfold Line.atR A B C;field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hh.2.2
 exact ⟨ha,hb,by linarith («discharger»:=by clear * -;grobner -abstractProof) only [h0.1],h0.2⟩
end Packed.Four.Fr
namespace Packed.Four.Fr
lemma circle {i:ℕ} (p:At) (h:0 < i∧i≤256):
   0≤ ev p (sinF i)∧0≤ ev p (cosF i)∧ev p (cosF i) < 1∧
   ev p (cosF i)^2+ev p (sinF i)^2=1:=by
 simp only [cosF,sinF,rat_ev]
 push_cast
 have hi:0 < (i:ℝ):=by exact_mod_cast h.1
 have hi':(i:ℝ)≤256:=by exact_mod_cast h.2
 refine ⟨by positivity,div_nonneg (by nlinarith («discharger»:=by clear * -;grobner -abstractProof)) (by positivity),?_,?_⟩
 · rw [div_lt_one (by positivity)];nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 field_simp;(clear * -;grobner -abstractProof)
abbrev radF_ok {p:At} {s c t:Fr} {z w:ℝ}
   (_hs:0 < ev p s) (he:ev p s=z+w-1) (hc:0≤ ev p c) (ht:0≤ ev p t)
   (hc':ev p c≤1) (hu:z≤ ev p (zU s)) (hz:0 < z)
   (hp:z^2≤ ev p s*pu (ev p s)) (hd:z-ev p s≤ eu (ev p s)*ev p s^2):
   ev p s*ev p (radF s c t)≤ chord z (ev p c) (ev p t)+w-1:=by
 have hq:z^2*(1+11/20*ev p c*z)≤ ev p s*pu (ev p s)*(1+11/20*ev p c*ev p (zU s)):=by
   gcongr;exact (sq_nonneg _).trans hp
 have hu':ev p (puF s)=pu (ev p s):=by
   simp only [puF,add_ev,mul_ev,pow_ev,rat_ev,num_ev 1,pu,eu]
   push_cast;(clear * -;grobner -abstractProof)
 simp only [radF,add_ev,mul_ev,sub_ev,pow_ev,hu',rat_ev,num_ev 1,chord]
 push_cast;unfold eu at hd
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1-ev p c)*hd+ev p t*(1+ev p t)/4*hq+he
end Packed.Four.Fr
namespace Packed.Four.Fr
set_option maxHeartbeats 1500000 in
abbrev Aux.polar {u:Aux} {ck:Fr→ Bool} {p:At} {s m x:Fr} {i:ℕ}
   {z v:ℝ} (hck:Sound ck) (hz:0 < z) (hz':z≤1/10)
   (hv:0≤ v) (hw:v^2=1-z^2) (he:ev p s=z+v-1)
   (h:u.testP ck s m x i=true):
   u.join.valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 obtain ⟨hs,hs',hz1,hz2,hz3,hi⟩:=zeta_env hz hz' hv hw he
 obtain ⟨hl,hu,hu'⟩:=zen hs hs' hz1 hz2
 rw [← zU_ev p s] at hu
 unfold Aux.testP at h
 dsimp only at h
 rw [Bool.and_eq_true,decide_eq_true_eq] at h
 obtain ⟨h,h'⟩:=h
 obtain ⟨hc,ht,ht',hc'⟩:=circle p h
 have hp:z^2≤ ev p s*pu (ev p s):=by
   unfold pu;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hz3+(1+ev p s)*hz2
 have hd:=radF_ok hs he hc ht (by nlinarith («discharger»:=by clear * -;grobner -abstractProof)) hu hz hp hz2
 replace h':=(fun {a:List Fr} (j:allPos ck a=true) (f:Fr) (hf:f ∈ a)=>
   hck p f (List.all_eq_true.mp j f hf)) h'
 simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true,
   sub_ev,mul_ev,add_ev,pow_ev,rat_ev,num_ev 0,num_ev 1,num_ev 4,num_ev 6] at h'
 push_cast at h'
 obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12⟩:=h'
 have ha:0 < ev p u.v:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [q1]
 have hb:0 < ev p u.w:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [q3]
 simp only [Aux.join,Frame.valid,mul_ev]
 refine ⟨mul_pos ha hb,mul_nonneg q2 hb.le,mul_nonneg q4 ha.le,?_⟩
 intro r t hr hru ht0
 rw [mul_div_mul_right _ _ hb.ne',mul_comm (ev p u.b),mul_div_mul_left _ _ ha.ne',
   mul_div_cancel_right₀ _ (mul_pos ha hb).ne']
 apply polar_pair (w:=v) hz hz' hc ht ht' hc' hw hr hru ht0 hs.le q5
   (by linarith («discharger»:=by clear * -;grobner -abstractProof) only [q6]:ev p u.f≤0) (sub_nonneg.mp q7)
 · exact (div_le_iff₀ ha).mpr (sub_nonneg.mp q8)
 · rw [div_mul_eq_mul_div];exact (div_le_iff₀ ha).mpr (sub_nonneg.mp q10)
 · apply (div_le_iff₀ hb).mpr
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) q9+ev p u.w*hd
 · rw [div_mul_eq_mul_div];apply (div_le_iff₀ hb).mpr
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) q11+ev p u.w*hd
 · rw [hi];linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) ev p s*q12+hd
end Packed.Four.Fr
namespace OrderStep
open OMA.S_arxiv_2410_10147
variable {n:ℕ}
def HighOrder:Prop:=
 ∀ {n:ℕ} (ρ d w:ℝ),0≤ ρ→ ρ≤1→ (1-ρ)/2=d^2 →
   0 < d→ 10*d≤3→ 0≤ w→ w^2=1-d^2 →
   ∀ g:Cube n→ Bool,Ordered g→ bias g=0→ d+w-1≤2*surplus ρ g
abbrev high_stab (hh:HighOrder) {ρ:ℝ} (hρ:41/50≤ ρ) (hu:ρ < 1)
   {f:Cube n→ Bool} (hf:Balanced f) (k:Fin n) (s:Bool):
   stab ρ f≤ stab ρ (fun x=>x k == s):=by
 have h0:0≤ ρ:=by grind_linarith -abstractProof
 obtain ⟨g,hg,hg',ho⟩:=sorted h0 hu.le f
 have hm:mass f=1/2:=balanced_avg_indicator hf
 have hb:bias g=0:=by rw [bias,hg,hm];(clear * -;grobner -abstractProof)
 let d:=Real.sqrt ((1-ρ)/2)
 let w:=Real.sqrt ((1+ρ)/2)
 have hd:0 < d:=Real.sqrt_pos.2 (by grind_linarith -abstractProof)
 have hw:0≤ w:=Real.sqrt_nonneg _
 have he:d^2=(1-ρ)/2:=Real.sq_sqrt (by grind_linarith -abstractProof)
 have hw':w^2=(1+ρ)/2:=Real.sq_sqrt (by grind_linarith -abstractProof)
 have hx:10*d≤3:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof) only [hρ,he]
 have hj:=hh ρ d w h0 hu.le he.symm hd hx hw (by grind_linarith -abstractProof) g ho hb
 have h:d+w-1≤2*surplus ρ f:=by linarith («discharger»:=by clear * -;grobner -abstractProof) only [hj,hg']
 rw [surplus,hm] at h
 rw [stab_dictator,stab_eq_one_sub_two_avg_sqrt _ hf]
 unfold d w at h
 linarith («discharger»:=by clear * -;grobner -abstractProof) only [h]
abbrev all_stab (hh:HighOrder) {ρ:ℝ} (_hn:1≤ n) (hρ:0≤ ρ) (hu:ρ≤1)
   {f:Cube n→ Bool} (hf:Balanced f) (k:Fin n) (s:Bool):
   stab ρ f≤ stab ρ (fun x=>x k == s):=by
 rcases hρ.eq_or_lt with e|h
 · subst ρ; exact stab_zero_le hf k s
 rcases hu.eq_or_lt with e|h1
 · subst ρ; exact stab_one_le hf k s
 rcases le_total (41/50) ρ with h2|h2
 · exact high_stab hh h2 h1 hf k s
 have ht:=high_stab hh (ρ:=41/50) le_rfl (by norm_num) hf k s
 have hb:0≤ gap (sgn f) (41/50):=by
   linarith («discharger»:=by clear * -;grobner -abstractProof) only [gap_eq hf (41/50) k s,mul_nonneg (Real.sqrt_nonneg 2) (sub_nonneg.mpr ht)]
 apply sub_nonneg.mp
 apply nonneg_of_mul_nonneg_right _ (Real.sqrt_pos.mpr (show (0:ℝ) < 2 by norm_num))
 rw [gap_eq hf]
 exact mul_nonneg (by norm_num) (below82 hf hb ρ h h2)
theorem both_stab (hh:HighOrder) (n:ℕ) (ρ:ℝ) (hn:1≤ n)
   (hρ:0≤ ρ) (hu:ρ≤1) (f:Cube n→ Bool) (hf:Balanced f)
   (k:Fin n) (s:Bool):
   stab ρ f≤ stab ρ (fun x=>x k == s)∧
   stabSym ρ f≤ stabSym ρ (fun x=>x k == s):=by
 have h:=all_stab hh hn hρ hu hf k s
 rw [stabSym_eq_add,stabSym_eq_add,not_dictator]
 exact ⟨h,add_le_add h (all_stab hh hn hρ hu (balanced_not hf) k (!s))⟩
def ShadeOK (s z:ℝ) (K:ℝ→ ℝ) (P:ℝ→ ℝ→ ℝ) (S:ℝ→ ℝ→ ℝ):=
 ∀ y u:ℝ,0≤ u→ |y|+u≤1→ ∀ v:ℝ,0≤ v→ |y-u|+v≤1 →
   ∃ a l t c:ℝ,0≤ a∧a≤1∧a≤1+6*s*K y∧
     1≤ l∧1+6*s*K (y-u)≤ l∧0≤ t∧t^2+c^2=1∧
     l*s*S y u≤ a*(t*s*P (y-u) v+2*l*(c*z-251/500*z^2*t-z^2)*u)
abbrev shade_step {ρ z s:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1)
   (hz:0≤ z) (hz':z≤1/10) (hp:(1-ρ)/2=z^2)
   {K:ℝ→ ℝ} {P S:ℝ→ ℝ→ ℝ} (hh:ShadeOK s z K P S)
   {f:Cube (n+1)→ Bool} (hf:Ordered f)
   (hlo:let g:=secAt f false; s*P (bias g) (inf₁ g)≤2*moment ρ (hc8 s (K (bias g))) g):
   s*S (bias f) (inf₁ f)≤2*shadow ρ (hc8 s (K (bias f))) f:=by
 have hl:=first_bounds (cut_ordered hf false)
 rw [(split_bounds hf).1] at hl
 obtain ⟨a,l,t,c,ha,ha',hk,hl1,hk',ht,hc,hw⟩:=
   hh _ _ (first_bounds hf).1 (first_bounds hf).2 _ hl.1 hl.2
 rw [← (split_bounds hf).1] at hk' hw
 have hl0:0≤ l:=by grind_linarith -abstractProof
 let d:=c*z-251/500*z^2*t-z^2
 let J (r:ℝ):=r-r^2
 let g:=secAt f false
 let k:=K (bias f)
 have hq (x:Cube n):a*(t*J (Real.sqrt (noise ρ g x))+
     d*(noise ρ (secAt f true) x-noise ρ g x)) ≤
     hc8 s k (Real.sqrt (noise ρ f (Fin.cons false x))):=by
   have hn:noise ρ g x≤ noise ρ (secAt f true) x:=by
     rw [noise_eq_T,noise_eq_T]
     apply Finset.sum_le_sum
     intro y _
     apply mul_le_mul_of_nonneg_right _ (kernel_nonneg (by grind_linarith -abstractProof) hρ' x y)
     have h:g y≤ secAt f true y:=cut_mono hf y
     dsimp only
     cases l:g y<;>cases r:secAt f true y<;>simp [l,r] at h ⊢
     exact (show ¬ true≤ false by decide) h |>.elim
   have h0:=noise_nonneg hρ hρ' g x
   have hu:=noise_nonneg hρ hρ' (secAt f true) x
   have hb:=sh_point hz hz' (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hn)
     (Real.sqrt_le_one.mpr (noise_le_one hρ hρ' _ _)) ht hc
   rw [Real.sq_sqrt h0,Real.sq_sqrt hu] at hb
   have hm:=(mix_step hρ hρ' f x).1
   rw [hp] at hm
   rw [← hm] at hb
   have he:=hc8_scale (s:=s) (k:=k) (u:=0) (L:=1) (B:=a)
     (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (noise_le_one hρ hρ' f (Fin.cons false x)))
     ha' (by simpa using hk)
   rw [one_mul] at he
   apply le_trans _ he
   unfold hc8
   simp only [mul_zero,zero_mul,add_zero]
   exact mul_le_mul_of_nonneg_left (by unfold d J;rw [Real.sq_sqrt h0];exact hb) ha
 have he:=avg_mono hq
 rw [avg_const_mul,avg_add,avg_const_mul,avg_const_mul,avg_sub (noise ρ (secAt f true)) (noise ρ g),mean_post,mean_post] at he
 have he':=avg_mono (fun x=>hc8_scale (s:=s) (k:=0) (u:=K (bias g)) (L:=l) (B:=1)
   (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (noise_le_one hρ hρ' g x))
   hl1 (by simpa [g] using hk'))
 simp only [mul_zero,zero_mul,add_zero,one_mul,avg_const_mul] at he'
 apply le_of_mul_le_mul_left _ (show 0 < l by grind_linarith -abstractProof)
 unfold shadow
 dsimp only [moment] at hlo
 change _≤ a*(t*s*P (bias (secAt f false)) (inf₁ (secAt f false))+2*l*(c*z-251/500*z^2*t-z^2)* (mass (secAt f true)-mass (secAt f false))) at hw
 simp only [g,d,J,k] at he he' hw ⊢
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hw+a*t*hlo+2*a*t*he' + 2*l*he
def Pair8 (s z k:ℝ) (G H:ℝ→ ℝ) (a b c:ℝ):=
 ∀ r t:ℝ,0≤ r→ r≤ t→ t≤1 →
   a*G r+b*H t+s*c*(t^2-r^2)≤ hc8 s k (mix (z^2) r t)+hc8 s k (mix (z^2) t r)
def Step8 (s z:ℝ) (K:ℝ→ ℝ) (P:ℝ→ ℝ→ ℝ) (S:ℝ→ ℝ→ ℝ):=
 ∀ m x u v:ℝ,0 < x→ |m|+x≤1→ 0≤ u→ |m-x|+u≤1 →
   0≤ v→ |m+x|+v≤1→ u+v≤2*x →
   let l:=m-x
   let r:=m+x
   let G:=hc8 s (K l)
   let H:=hc8 s (K r)
   let F:=Pair8 s z (K m)
   (∃ a b c:ℝ,0≤ a∧0≤ b∧
     ((F G H a b c∧2*P m x≤ a*P l u+b*P r v+2*c*x)∨
      (F (kM z s l) H a b c∧2*P m x≤ a*kP z l+b*P r v+2*c*x)))∨
   (|l| < 1∧∃ a b c d e:ℝ,0≤ a∧0≤ b∧0≤ e∧
      F G H (a+e) b (c-d)∧F G H a b (c+d)∧
      2*P m x≤ a*P l u+b*P r v+e/2*S l u+2*c*x+(1-2*z^2)*d*(v-u))
lemma at_zero (f:Cube 0→ Bool):|bias f|=1:=by
 let e:Cube 0:=fun i=>Fin.elim0 i
 have he:f= fun _=>f e:=funext fun x=>congrArg f (Subsingleton.elim x e)
 rw [he,bias,mass,avg_const]
 cases f e<;>norm_num
abbrev ind8 {ρ z s:ℝ} (hρ:0≤ ρ) (hρ':ρ≤1) (hp:(1-ρ)/2=z^2)
   (hz:0 < z) (hz':z≤1/10) (hs:0≤ s) (hs':s≤ z*(1-z/2))
   {K:ℝ→ ℝ} {P S:ℝ→ ℝ→ ℝ} (hh:ShadeOK s z K P S)
   (h0:∀ m,|m|=1→ P m 0≤0) (hw:Step8 s z K P S)
   {f:Cube n→ Bool} (hf:Ordered f):
   s*P (bias f) (inf₁ f)≤2*moment ρ (hc8 s (K (bias f))) f:=by
 induction n using Nat.strong_induction_on with
 | h n ih=>
   cases n with
   | zero=>
     have h1:=h0 _ (at_zero f)
     rw [inf₁]
     apply le_trans (mul_nonpos_of_nonneg_of_nonpos hs h1)
     let e:Cube 0:=fun i=>Fin.elim0 i
     have he:f= fun _=>f e:=funext fun x=>congrArg f (Subsingleton.elim x e)
     have hv (b:Bool) (x:Cube 0):noise ρ (fun _=>b) x=(if b then (1:ℝ) else 0):=
       T_const ρ _ _
     rw [he,moment]
     simp only [hv,avg_const]
     cases f e<;>norm_num [hc8,bump]
   | succ n=>
     obtain ⟨hl,hr,hx⟩:=split_bounds hf
     have hL:=cut_ordered hf false
     have hR:=cut_ordered hf true
     have ha:=ih n (by omega) hL
     have hb:=ih n (by omega) hR
     obtain ⟨hu,hu'⟩:=first_bounds hL
     obtain ⟨hv,hv'⟩:=first_bounds hR
     rw [hl] at ha hu'
     rw [hr] at hb hv'
     rcases (first_bounds hf).1.eq_or_lt with hx0|hx0
     · have he:secAt f false=secAt f true:=by
         funext x
         by_contra h
         have hlt:mass (secAt f false) < mass (secAt f true):=by
           apply mul_lt_mul_of_pos_left _ (two_zpow_neg_pos n)
           apply Finset.sum_lt_sum
           · intro y _
             have hy:=cut_mono hf y
             cases a:secAt f false y<;>cases b:secAt f true y<;>simp [a,b] at hy ⊢
             exact (show ¬true≤ false by decide) hy |>.elim
           refine ⟨x,Finset.mem_univ _,?_⟩
           have hy:=cut_mono hf x
           cases a:secAt f false x<;>cases b:secAt f true x<;>simp [a,b] at hy h ⊢
           exact (show ¬true≤ false by decide) hy |>.elim
         rw [inf₁] at hx0
         grind_linarith -abstractProof
       have ha0:inf₁ (secAt f false)=inf₁ f:=by grind_linarith -abstractProof
       rw [ha0,show bias f-inf₁ f=bias f by grind_linarith -abstractProof] at ha
       have ht (b:Bool) (x:Cube n):
           noise ρ f (Fin.cons b x)= noise ρ (secAt f false) x:=by
         rw [post_step,← he]
         cases b<;>simp [bit]<;>(clear * -;grobner -abstractProof)
       unfold moment at ha ⊢
       rw [avg_succ]
       simp only [ht]
       linarith («discharger»:=by clear * -;grobner -abstractProof) only [ha]
     rcases hw _ _ _ _ hx0 (first_bounds hf).2 hu hu' hv hv' hx with
       ⟨a,b,c,hA,hB,hh'⟩ | ⟨hl',a,b,c,d,e,hA,hB,hE,hp1,hp2,hP⟩
     · rcases hh' with ⟨hG,hP⟩ | ⟨hG,hP⟩
       · have h:=moment_step hρ hρ' f (cut_mono hf) (hc8 s (K (bias f)))
           (hc8 s (K (bias f-inf₁ f))) (hc8 s (K (bias f+inf₁ f))) (a:=a) (b:=b) (c:=s*c) (by rw [hp]; exact hG)
         change _ + _ + s*c*inf₁ f≤ _ at h
         linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h+s/2*hP+a/2*ha+b/2*hb
       have hk:=k_ind hρ hρ' hp hz (by grind_linarith -abstractProof) hs hs' hL
       rw [hl] at hk
       have h:=moment_step hρ hρ' f (cut_mono hf) (hc8 s (K (bias f)))
         (kM z s (bias f-inf₁ f)) (hc8 s (K (bias f+inf₁ f))) (a:=a) (b:=b) (c:=s*c) (by rw [hp]; exact hG)
       change _ + _ + s*c*inf₁ f≤ _ at h
       linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h+s/2*hP+a/2*hk+b/2*hb
     rw [← hl] at hl'
     cases n with
     | zero=>exact absurd (at_zero _) hl'.ne
     | succ n=>
       have hsh:=shade_step hρ hρ' hz.le hz' hp hh hL
         (ih n (by omega) (cut_ordered hL false))
       rw [hl] at hsh
       let H:=hc8 s (K (bias f+inf₁ f))
       have h:=depth_two hρ hρ' f hf (hc8 s (K (bias f))) (hc8 s (K (bias f-inf₁ f)))
         (fun t=>b*H t) (a:=a) (b:=e) (c:=s*c) (d:=s*d) (by
           intro r t h1 h2 h3
           rw [hp,mul_sub s c d |>.symm,mul_add s c d |>.symm]
           exact ⟨hp1 _ _ h1 h2 h3,hp2 _ _ h1 h2 h3⟩)
       have hm:moment ρ (fun t=>b*H t) (secAt f true) =
           b*moment ρ H (secAt f true):=avg_const_mul _ _
       dsimp only at h
       rw [hm] at h
       unfold H at h
       rw [show 1-2*z^2= ρ by grind_linarith -abstractProof] at hP
       linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h+s/2*hP+a/2*ha+b/2*hb+e/4*hsh
end OrderStep
open OrderStep
namespace Packed.Four.Fr
def D0 (neg:Bool) (s y:ℝ):=
 if neg then (99595/100000)+y*((-14730/100000)+y*((-184640/100000)+y*(-64930/100000)))+s*((2440/100000)+y*(24350/100000))
 else (99455/100000)+y*((-23370/100000)+y*((-34900/100000)+y*(-69440/100000)))+s*((1820/100000)+y*(-107350/100000))
def D1 (neg:Bool) (s y:ℝ):=
 if neg then (78075/100000)+y*((54930/100000)+y*((-41230/100000)+y*(-21070/100000)))+s*((-59350/100000)+y*(63330/100000))
 else (90105/100000)+y*((47830/100000)+y*((-211080/100000)+y*(74060/100000)))+s*((-37340/100000)+y*(-34560/100000))
def shade (s y u:ℝ):=
 if -1/2≤ y∧y < 1/2 then max (D0 (y < 0) s y) (D1 (y < 0) s y+(if y<0 then u else 7/10*u)) else 0
lemma sh0_ev (p:At) (b:Bool) (s y:Fr):
   ev p (sh0 b s y)=D0 b (ev p s) (ev p y):=by
 cases b<;>simp [sh0,D0,add_ev,mul_ev,rat_ev]
lemma sh1_ev (p:At) (b:Bool) (s y:Fr):
   ev p (sh1 b s y)=D1 b (ev p s) (ev p y):=by
 cases b<;>simp [sh1,D1,add_ev,mul_ev,rat_ev]
lemma pu_ev (p:At) (s:Fr):ev p (puF s)=pu (ev p s):=by
 simp [puF,pu,eu,add_ev,mul_ev,pow_ev,num_ev 1,rat_ev];(clear * -;grobner -abstractProof)
lemma zu_ev (p:At) (s:Fr):ev p (zuF s)=zu (ev p s):=by
 simp only [zuF,zu,el,add_ev,mul_ev,pow_ev,num_ev 1,rat_ev]; push_cast;(clear * -;grobner -abstractProof)
lemma factor_ev (p:At) (s y:Fr) (b:Bool):
   ev p (factor b s y)=if b then 1+6*ev p s*K8 (ev p s) (ev p y) else 1:=by
 cases b<;>simp [factor,add_ev,mul_ev,num_ev 1,num_ev 6,rk_ev]
abbrev k_range {s m:ℝ} (hs:0≤ s) (hs':s≤19/200) (hm:|m|≤1):
   0≤1+6*s*K8 s m∧(m≤0→ 1+6*s*K8 s m≤1)∧
     (0≤ m→ 1≤1+6*s*K8 s m):=by
 have h1:=(abs_le.mp hm).1
 have h2:=(abs_le.mp hm).2
 have ht:m^2≤1:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 let v:=(135-213*s)/1000+m*(-35/100*s+65/1000*m)
 have hv:0≤ v:=by
   unfold v;linarith («discharger»:=by clear * -;grobner -abstractProof) only [sq_nonneg m,hs',mul_le_mul_of_nonneg_left h2 hs]
 have hw:v≤1:=by
   unfold v;linarith («discharger»:=by clear * -;grobner -abstractProof) only [ht,hs',hs,mul_le_mul_of_nonneg_left h1 hs]
 have hK:K8 s m=m*v:=rfl
 have hk:-1≤ K8 s m:=by rw [hK];nlinarith («discharger»:=by clear * -;grobner -abstractProof)
 rw [hK] at *
 exact ⟨by linarith («discharger»:=by clear * -;grobner -abstractProof) only [hs',mul_le_mul_of_nonneg_left hk hs],
   fun h=>by linarith («discharger»:=by clear * -;grobner -abstractProof) only [mul_nonpos_of_nonneg_of_nonpos hs (mul_nonpos_of_nonpos_of_nonneg h hv)],
   fun h=>by linarith («discharger»:=by clear * -;grobner -abstractProof) only [show 0≤ s*(m*v) by positivity]⟩
def ShOK (w:Table) (i j:ℕ) (t:Tile) (p:At):=
 let l:=t.view Node.u
 let y:=t.view Node.v*rat 1 8-1
 let m:=l*rat 1 8-1
 let u:=y-m
 let s:=t.noise
 let P:=spline w 0 i s l
 let A:=ev p (factor (j < 8) s y)
 let L:=ev p (factor (8≤ i) s m)
 let D:=fun R:ℝ=>A^2*(R^2+(2*L*zu (ev p s)*ev p u)^2)
 let c:=2*A*L*pu (ev p s)*ev p u
 ∃ R:ℝ,0≤ R∧(R=0∨R≤ ev p P-251/250*pu (ev p s)*L*ev p u)∧
   (L*D0 (j < 8) (ev p s) (ev p y)+c)^2≤ D R∧
   (L*(D1 (j < 8) (ev p s) (ev p y)+(if j<8 then ev p u else 7/10*ev p u))+c)^2≤ D R
abbrev shTest_ok {w:Table} {i j k:ℕ} {t:Tile} (p:At) (h:shTest w i j t k ≠ 0):
   ShOK w i j t p:=by
 have h1:∀ a ∈ shList w i j t (k%8=5),0≤ ev p a:=by
   intro a ha
   let test:=if j < 8 then pos 380 13 13 13 else if i < 8 then pos 285 9 9 9 else pos 380 15 15 13
   have H:(shList w i j t (k%8=5)).all test=true:=by
     change (if (shList w i j t (k%8=5)).all test then k/8 else 0) ≠ 0 at h
     by_contra hn; rw [if_neg hn] at h; contradiction
   have q:=List.all_eq_true.mp H a ha
   unfold test at q
   split at q
   · exact pos_ok p q
   split at q<;>exact pos_ok p q
 simp only [shList,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,forall_const,and_true] at h1
 obtain ⟨hr,h0,h1⟩:=h1
 unfold ShOK
 refine ⟨_,hr,?_,?_,?_⟩
 · unfold shR
   split
   · right
     simp only [sub_ev,mul_ev,rat_ev,pu_ev];norm_num
   left
   simp [num_ev 0]
 all_goals
   have ev_if (a b:Fr):ev p (if j<8 then a else b)= if j<8 then ev p a else ev p b:=by split<;>rfl
   simp only [sub_ev,mul_ev,add_ev,pow_ev,num_ev 1,num_ev 2,rat_ev,ev_if,sh0_ev,sh1_ev,pu_ev,zu_ev] at h0 h1 ⊢
   push_cast at h0 h1 ⊢
   first | exact sub_nonneg.mp h0 | exact sub_nonneg.mp h1
end Packed.Four.Fr
namespace Packed.Four.Fr
def ShCert (w:Table):Prop:=
 ∀ i j:ℕ,∀ b:Bool,i≤ j→ 4≤ j→ j < 12→ (i=j→ b=false) →
   ∃ k,accept (shTest w i j) (shSeed i j b) k=true
abbrev sh_cert {w:Table} (h:ShCert w) {s z:ℝ} (hs:0 < s) (hs':s < 19/200)
   (hu₁:z^2≤ s*pu s) (hu₂:s*zu s≤ z):
   ShadeOK s z (K8 s) (bound w s) (shade s):=by
 intro y u hu hy v hv hm
 have ha:=k_range hs.le hs'.le (show |y|≤1 by grind_linarith -abstractProof)
 have hl:=k_range hs.le hs'.le (show |y-u|≤1 by grind_linarith -abstractProof)
 by_cases hc:-1/2≤ y∧y < 1/2
 case neg=>
   refine ⟨0,max 1 (1+6*s*K8 s (y-u)),1,0,le_rfl,zero_le_one,ha.1,le_max_left ..,
     le_max_right ..,zero_le_one,by norm_num,?_⟩
   rw [shade,if_neg hc];simp
 have h00:0≤ coord (y-u):=by unfold coord;linarith [neg_le_abs (y-u)]
 have h01:coord y < 12:=by unfold coord;linarith [hc.2]
 have h02:4≤ coord y:=by unfold coord;linarith [hc.1]
 have h03:coord (y-u)≤ coord y:=by unfold coord;grind_linarith -abstractProof
 obtain ⟨i,j,b,hij,hj,hj',hij',ht,hi0,hi1,hj0,hj1⟩:=sh_grid h00 h01 h02 h03 hs hs'
 obtain ⟨k,hk⟩:=h i j b hij hj hj' hij'
 refine visit_ok ht ?_ hk
 intro t k ht hk
 obtain ⟨p,hp,hq,hs₀⟩:=ht.rep
 have e:ev p (t.view Node.v*rat 1 8-1)=y:=by
   rw [sub_ev,mul_ev,rat_ev,num_ev 1,hq,coord];push_cast;(clear * -;grobner -abstractProof)
 have e':ev p (t.view Node.u*rat 1 8-1)=y-u:=by
   rw [sub_ev,mul_ev,rat_ev,num_ev 1,hp,coord];push_cast;(clear * -;grobner -abstractProof)
 have hj8:j < 8↔y < 0:=by
   unfold coord at hj0 hj1
   constructor
   · intro hh
     have:(j:ℝ)≤7:=by exact_mod_cast (by omega:j≤7)
     grind_linarith -abstractProof
   intro hh;exact_mod_cast (show (j:ℝ) < 8 by grind_linarith -abstractProof)
 let A:=if y < 0 then 1+6*s*K8 s y else 1
 let L:=if 8≤ i then 1+6*s*K8 s (y-u) else 1
 have hA:0≤ A∧A≤1∧A≤1+6*s*K8 s y:=by
   unfold A;split
   next h=>exact ⟨ha.1,ha.2.1 h.le,le_rfl⟩
   next h=>exact ⟨zero_le_one,le_rfl,ha.2.2 (by grind_linarith -abstractProof)⟩
 have hL:1≤ L∧1+6*s*K8 s (y-u)≤ L:=by
   unfold L;unfold coord at hi0 hi1
   split
   next h=>
     have:(8:ℝ)≤ i:=by exact_mod_cast h
     exact ⟨hl.2.2 (by grind_linarith -abstractProof),le_rfl⟩
   next h=>
     have:(i:ℝ)≤7:=by exact_mod_cast (by omega:i≤7)
     exact ⟨le_rfl,hl.2.1 (by grind_linarith -abstractProof)⟩
 have H:=shTest_ok p hk
 simp only [ShOK,factor_ev,spline_ev,hs₀,decide_eq_true_eq,hj8,e,e',sub_ev,hp,sub_sub_cancel] at H
 obtain ⟨R,hr,hr',h0,h1⟩:=H
 have hR:R=0∨R≤ bound w s (y-u) v-251/250*pu s*L*u:=by
   rcases hr' with hh|hh
   · exact Or.inl hh
   right
   have h₁:=pr_le (w:=w) (s:=s) (m:=y-u) (x:=v)
   rw [pr_of w 0 i hi0 hi1] at h₁
   exact hh.trans (sub_le_sub_right h₁ _)
 have hx:(L*shade s y u+2*A*L*pu s*u)^2≤ A^2*(R^2+(2*L*zu s*u)^2):=by
   simp only [shade,if_pos hc]
   rcases le_total (D0 (y < 0) s y) (D1 (y < 0) s y+(if y<0 then u else 7/10*u)) with h|h
   · rw [max_eq_right h];exact h1
   rw [max_eq_left h];exact h0
 obtain ⟨t,c,h1,h2,h3⟩:=cert_shade hs hu₁ hu₂ hA.1 hL.1 hu hr rfl hR hx
 exact ⟨A,L,t,c,hA.1,hA.2.1,hA.2.2,hL.1,hL.2,h1,h2,h3⟩
end Packed.Four.Fr
namespace Packed.Four.Fr
def Passage (s z k:ℝ) (G H:ℝ→ ℝ) (x u v M L R S:ℝ):=
 ∃ a b c d e:ℝ,0≤ a∧0≤ b∧0≤ e∧
   Pair8 s z k G H (a+e) b (c-d)∧Pair8 s z k G H a b (c+d)∧
   2*M≤ a*L+b*R+e/2*S+2*c*x+(1-2*z^2)*d*(v-u)
abbrev cross {p:At} {a b:Frame} {s z k:ℝ} {G H:ℝ→ ℝ}
   {x u v M L R S B:ℝ} (ha:a.valid p s z k G H) (hb:b.valid p s z k G H)
   (hh:∀ t,0≤ t→ t≤1→ 0≤ H t)
   (he:0≤ ev p b.a*ev p a.v-ev p a.a*ev p b.v)
   (hB:0≤ B) (h₁:B≤ ev p b.b*ev p a.v) (h₂:B≤ ev p a.b*ev p b.v)
   (hw:2*(ev p a.v*ev p b.v)*M ≤
     ev p a.a*ev p b.v*L+B*R+(ev p b.a*ev p a.v-ev p a.a*ev p b.v)/2*S+
     (ev p a.c*ev p b.v+ev p b.c*ev p a.v)*x+
     (1-2*z^2)*(ev p a.c*ev p b.v-ev p b.c*ev p a.v)/2*(v-u)):
   Passage s z k G H x u v M L R S:=by
 obtain ⟨ha0,ha1,_,haf⟩:=ha
 obtain ⟨hb0,_,_,hbf⟩:=hb
 let A:=ev p a.a/ev p a.v
 let T:=ev p b.a/ev p b.v
 let C:=ev p a.c/ev p a.v
 let D:=ev p b.c/ev p b.v
 let W:=B/(ev p a.v*ev p b.v)
 have hwa:W≤ ev p a.b/ev p a.v:=by unfold W;field_simp;simpa [mul_comm] using h₂
 have hwb:W≤ ev p b.b/ev p b.v:=by unfold W;field_simp;simpa [mul_comm] using h₁
 refine ⟨A,W,(C+D)/2,(C-D)/2,T-A,div_nonneg ha1 ha0.le,
   div_nonneg hB (mul_pos ha0 hb0).le,?_,?_,?_,?_⟩
 · unfold T A;field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) he
 · rw [show A+(T-A)=T by (clear * -;grobner -abstractProof),show (C+D)/2-(C-D)/2=D by (clear * -;grobner -abstractProof)]
   intro y t hy hyt ht
   exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hwb (hh t (hy.trans hyt) ht))) le_rfl |>.trans (hbf y t hy hyt ht)
 · rw [show (C+D)/2+(C-D)/2=C by (clear * -;grobner -abstractProof)]
   intro y t hy hyt ht
   exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hwa (hh t (hy.trans hyt) ht))) le_rfl |>.trans (haf y t hy hyt ht)
 · unfold T A W C D;field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) 2*hw
abbrev two_pay {p:At} {a b:Frame} {m s x:Fr} {z k:ℝ} {G H:ℝ→ ℝ}
   {u v M L R:ℝ} {r h:Bool} {ck:Fr→ Bool} (hc:Sound ck)
   (ha:a.valid p (ev p s) z k G H) (hb:b.valid p (ev p s) z k G H)
   (hh:∀ t,0≤ t→ t≤1→ 0≤ H t)
   (hy:-1/2≤ ev p (m-x)∧ev p (m-x) < 1/2)
   (hlo:ev p s*ev p (plF s)≤ z^2) (hhi:z^2≤ ev p s*ev p (puF s))
   (hu:0≤ u) (hv:0≤ v)
   (hf:matchF a b r ck=true)
   (hw:(paired a b s m x (ev p (m-x)<0) h r).holds p M L R u v):
   Passage (ev p s) z k G H (ev p x) u v M L R (shade (ev p s) (ev p (m-x)) u):=by
 simp only [matchF,Bool.and_eq_true] at hf
 have he:=hc p _ hf.1.1
 have hd:=hc p _ hf.1.2
 have hm:=hc p _ hf.2
 simp only [mul_ev,sub_ev] at he hd
 let B:=if r then b.b*a.v else a.b*b.v
 have hq:0≤ ev p B∧ev p B≤ ev p b.b*ev p a.v∧ev p B≤ ev p a.b*ev p b.v:=by
   cases r<;>simp only [B,Bool.false_eq_true,if_false,if_true,mul_ev,sub_ev,num_ev 0] at hm ⊢
   · exact ⟨mul_nonneg ha.2.2.1 hb.1.le,sub_nonneg.mp hm,le_rfl⟩
   exact ⟨mul_nonneg hb.2.2.1 ha.1.le,le_rfl,by push_cast at hm;linarith («discharger»:=by clear * -;grobner -abstractProof) only [hm]⟩
 apply cross ha hb hh he hq.1 hq.2.1 hq.2.2
 have h₁:=mul_nonneg hd (mul_nonneg hu (sub_nonneg.mpr hlo))
 have h₂:=mul_nonneg hd (mul_nonneg hv (sub_nonneg.mpr hhi))
 unfold B
 let y:=ev p (m-x)
 have hs0:=le_max_left (D0 (y<0) (ev p s) y) (D1 (y<0) (ev p s) y+(if y<0 then u else 7/10*u))
 have hs1:=le_max_right (D0 (y<0) (ev p s) y) (D1 (y<0) (ev p s) y+(if y<0 then u else 7/10*u))
 let T:=if h then D1 (y<0) (ev p s) y else D0 (y<0) (ev p s) y
 let J:ℝ:=if h then if y<0 then 1 else 7/10 else 0
 have hs:T+J*u≤ shade (ev p s) y u:=by
   rw [shade,if_pos hy]
   cases h
   · simpa [T,J] using hs0
   by_cases hy0:y<0<;>simpa [T,J,hy0] using hs1
 have tv:ev p (if h then sh1 (y<0) s (m-x) else sh0 (y<0) s (m-x))=T:=by
   cases h<;>simp [T,y,sh0_ev,sh1_ev]
 let E:=rat 1 2*(b.a*a.v-a.a*b.v)
 have jv:ev p (if h then (if decide (y<0) then E else rat 7 10*E) else 0)=J*ev p E:=by
   cases h
   · simp [J,num_ev 0]
   by_cases hy0:y<0<;>simp [J,hy0,mul_ev,rat_ev]
 unfold E at jv
 unfold y at jv tv
 simp only [sub_ev,decide_eq_true_eq] at tv jv
 simp only [Policy.holds,paired,decide_eq_true_eq,tv,jv,mul_ev,sub_ev,add_ev,rat_ev,num_ev 1,num_ev 2] at hw
 push_cast at hw
 have hm':=mul_le_mul_of_nonneg_left hs he
 linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) hw+h₁+h₂+hm'/2
end Packed.Four.Fr
end HalfOrder
namespace HalfOrder
open OrderStep
namespace Packed.Four.Fr
def Rated (L:Deck):=∀ i,hRegion (L i)=true
lemma span_pos (p:At) (h:ℕ):0 < ev p (spanH h):=by
 have hx:=p.hx
 have hy:=p.hy
 have hz:=p.hz
 refine div_pos ?_ (dpos (spanH h).hd)
 change (0:ℝ) < (((1:ℕ):ℝ)+((h >>> (12*0)%4096:ℕ):ℝ)+
   ((h >>> (12*2)%4096:ℕ):ℝ)*p.x+((h >>> (12*4)%4096:ℕ):ℝ)*p.y+
   (((h >>> (12*1)%4096:ℕ):ℝ)+((h >>> (12*3)%4096:ℕ):ℝ)*p.x+
   ((h >>> (12*5)%4096:ℕ):ℝ)*p.y)*p.z)
 positivity
abbrev oldDeal_ok {L:Deck} {s m x:Fr} {ck:Fr→ Bool} {j:ℕ} {p:At} {z v:ℝ}
   (hL:Rated L) (hc:Sound ck) (hz:0 < z) (hz':z≤1/10)
   (hv:0≤ v) (hw:v^2=1-z^2) (he:ev p s=z+v-1) (hx:0 < ev p x)
   (ht:(oldDeal L s m x ck j).ok=true):
   (oldDeal L s m x ck j).frame.valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 obtain ⟨hs,hs',_,_,_,hi⟩:=zeta_env hz hz' hv hw he
 have hh (k:ℕ):0 < ev p (scaleN x k):=by
   unfold scaleN;split
   · rw [mul_ev]; exact mul_pos (span_pos ..) hx
   split
   · rw [mul_ev,rat_ev];positivity
   next h=>
     rw [rat_ev];have hpos:0 < k-4095:=by omega
     positivity
 unfold oldDeal at ht ⊢
 dsimp only at ht ⊢
 split at ht
 next h=>
   rw [if_pos h]
   exact Aux.polar hc hz hz' hv hw he ht
 next h=>
   rw [if_neg h]
   exact gate_valid hc hz hz' hs hi (hh _) (wing_ok (hL _) (hL _) hs hs' (hh _))
     (wing_ok (hL _) (hL _) hs hs' (hh _)) ht
set_option maxHeartbeats 1400000 in
abbrev deal_ok {L:Deck} {s m x:Fr} {ck:Fr→ Bool} {j:ℕ} {p:At} {z v:ℝ}
   (hL:Rated L) (hc:Sound ck) (hz:0 < z) (hz':z≤1/10)
   (hv:0≤ v) (hw:v^2=1-z^2) (he:ev p s=z+v-1) (hx:0 < ev p x)
   (ht:(deal L s m x ck j).ok=true):
   (deal L s m x ck j).frame.valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 unfold deal at ht ⊢
 split at ht
 next h =>
   rw [if_pos h]
   exact oldDeal_ok hL hc hz hz' hv hw he hx ht
 next h =>
   rw [if_neg h]
   obtain ⟨hs,hs',_,_,_,hi⟩:=zeta_env hz hz' hv hw he
   have hh (i:ℕ):0 < ev p (rat (i+1:ℕ) 128):=by rw [rat_ev]; positivity
   have ray (u:Fr) (hu:0 < ev p u) (a b c:ℕ) :
       (rayN s (u*x) L a b c).Ok p (ev p u*ev p x/ev p s):=by
     rw [← mul_ev]
     exact wing_ok (hL _) (hL _) hs hs' (by rw [mul_ev];exact mul_pos hu hx)
   unfold freePick at ht ⊢
   dsimp only at ht ⊢
   exact fTicket_ok hc hz hz' hs hi hx (hh _) (ray _ (hh _) _ _ _) (ray _ (hh _) _ _ _) ht
set_option maxHeartbeats 1400000 in
abbrev chooseOne_ok {L:Deck} {s m x:Fr} {ck:Fr→ Bool} {j:ℕ} {p:At} {z v:ℝ}
   (hL:Rated L) (hc:Sound ck) (hz:0 < z) (hz':z≤1/10)
   (hv:0≤ v) (hw:v^2=1-z^2) (he:ev p s=z+v-1) (hx:0 < ev p x)
   (ht:(chooseOne L s m x ck j).ok=true):
   (chooseOne L s m x ck j).frame.valid p (ev p s) z (ev p (rk s m))
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 unfold chooseOne at ht ⊢
 split at ht
 next h =>
   rw [if_pos h]
   exact deal_ok hL hc hz hz' hv hw he hx ht
 next h =>
   rw [if_neg h]
   obtain ⟨hs,hs',_,_,_,hi⟩:=zeta_env hz hz' hv hw he
   have hh (i:ℕ):0 < ev p (rat (i+1:ℕ) 128):=by rw [rat_ev]; positivity
   have ray (u:Fr) (hu:0 < ev p u) (a b c:ℕ) :
       (rayN s (u*x) L a b c).Ok p (ev p u*ev p x/ev p s):=by
     rw [← mul_ev]
     exact wing_ok (hL _) (hL _) hs hs' (by rw [mul_ev];exact mul_pos hu hx)
   unfold miniPick at ht ⊢
   dsimp only at ht ⊢
   exact miniTicket_ok hc hz hz' hs hi hx (hh _) (ray _ (hh _) _ _ _) (ray _ (hh _) _ _ _) ht
end Packed.Four.Fr
namespace Packed.Four.Fr
def Win (s z k l _r x u v M L R S:ℝ) (G H:ℝ→ ℝ):=
 (∃ a b c:ℝ,0≤ a∧0≤ b∧
   ((Pair8 s z k G H a b c∧2*M≤ a*L+b*R+2*c*x)∨
    (Pair8 s z k (kM z s l) H a b c∧2*M≤ a*kP z l+b*R+2*c*x)))∨
   (|l| < 1∧Passage s z k G H x u v M L R S)
lemma pl_ev (p:At) (s:Fr):ev p (plF s)=ev p s/2+(1+ev p s)*el (ev p s)*ev p s:=by
 simp only [plF,add_ev,mul_ev,pow_ev,rat_ev,num_ev 1,el];push_cast;(clear * -;grobner -abstractProof)
lemma hc8pos {s k:ℝ} (h:0≤1+6*s*k) (t:ℝ) (ht:0≤ t) (ht':t≤1):
   0≤ hc8 s k t:=by
 have ha:=hc8_scale (B:=0) (u:=0) (s:=s) (L:=1) ht ht' zero_le_one
   (k:=k) (by simpa using h)
 simpa only [zero_mul,hc8,one_mul,bump] using ha
set_option maxHeartbeats 2000000 in
abbrev pay_ok {L:Deck} {cf cp:Fr→ Bool} {s m x:Fr} {i:ℕ} {M P Q:Family}
   {t:ℕ} {p:At} {z w a b c u v:ℝ}
   (hL:Rated L) (hf:Sound cf) (hc:Sound cp) (hz:0 < z) (hz':z≤1/10)
   (hw:0≤ w) (hw':w^2=1-z^2) (he:ev p s=z+w-1) (hx:0 < ev p x)
   (hi:(i:ℝ)≤ coord (ev p (m-x))) (hi':coord (ev p (m-x)) < i+1)
   (hu:0≤ u) (hu':|ev p (m-x)|+u≤1)
   (hv:0≤ v) (hv':|ev p (m+x)|+v≤1) (ht:u+v≤2*ev p x)
   (hma:IsBound p M (ev p x) a) (hpb:IsBound p P u b)
   (hqc:IsBound p Q v c) (hQ:ev p (Q 0).a≤ c)
   (h:testPay L cf cp s m x i M P Q t ≠ 0):
   Win (ev p s) z (ev p (rk s m)) (ev p (m-x)) (ev p (m+x)) (ev p x) u v a b c
     (shade (ev p s) (ev p (m-x)) u)
     (hc8 (ev p s) (ev p (rk s (m-x)))) (hc8 (ev p s) (ev p (rk s (m+x)))):=by
 have hcap:u≤1+ev p (m-x):=by linarith («discharger»:=by clear * -;grobner -abstractProof) [neg_le_abs (ev p (m-x))]
 have hcap':v≤1-ev p (m+x):=by linarith («discharger»:=by clear * -;grobner -abstractProof) [le_abs_self (ev p (m+x))]
 unfold testPay at h
 dsimp only at h
 split at h
 · split at h
   next h0=>
     obtain ⟨h1,h2,h3,h4⟩:=Aux.sound hf hz hz' hw hw' he hma h0
     exact .inl ⟨_,_,_,h1,h2,.inr ⟨h4,h3.trans (by gcongr)⟩⟩
   contradiction
 split at h
 case isFalse=>contradiction
 next ha=>
   have fa:=chooseOne_ok hL hf hz hz' hw hw' he hx ha
   let A:=(chooseOne L s m x cf (t/8)).frame
   split at h
   · obtain ⟨h1,h2,h3,h4⟩:=fa
     have h₁:=bills_ok hc hma hpb hqc h2 h3 h1.le hu hv ht hcap hcap'
       (a:=unitF A x) h
     refine .inl ⟨_,_,_,div_nonneg h2 h1.le,div_nonneg h3 h1.le,.inl ⟨h4,?_⟩⟩
     change 0 < ev p A.v at h1
     simp only [unitF,Policy.holds,mul_ev,num_ev 2,num_ev 0] at h₁
     push_cast at h₁
     change 2*a≤ ev p A.a/ev p A.v*b+ev p A.b/ev p A.v*c+2*(ev p A.c/ev p A.v)*ev p x
     field_simp;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h₁
   split at h
   case isFalse=>contradiction
   next hh=>
     obtain ⟨hi4,hi12,hb,hr⟩:=hh
     have fb:=deal_ok hL hf hz hz' hw hw' he hx hb
     let B:=(deal L s m x cf (chooseOne L s m x cf (t/8)).next).frame
     let r:=decide ((deal L s m x cf (chooseOne L s m x cf (t/8)).next).next%2=1)
     let Z:=paired A B s m x (i<8) (t%8=7) r
     have hp:0≤ ev p Z.B:=by
       change 0≤ ev p (if r then B.b*A.v else A.b*B.v)
       split<;>rw [mul_ev]
       · exact mul_nonneg fb.2.2.1 fa.1.le
       exact mul_nonneg fa.2.2.1 fb.1.le
     have h₁:=bills_ok hc hma hpb hqc (a:=Z)
       (by change 0≤ ev p (A.a*B.v);rw [mul_ev];exact mul_nonneg fa.2.1 fb.1.le)
       hp (by change 0≤ ev p (A.v*B.v);rw [mul_ev];exact mul_nonneg fa.1.le fb.1.le)
       hu hv ht hcap hcap' h
     obtain ⟨hs,hs',hz1,hz2,hz3,_⟩:=zeta_env hz hz' hw hw' he
     have h₀:-1/2≤ ev p (m-x)∧ev p (m-x) < 1/2:=by
       have h1:4≤(i:ℝ):=by exact_mod_cast hi4
       have h2:(i:ℝ)≤11:=by exact_mod_cast (by omega:i≤11)
       unfold coord at hi hi';constructor<;>grind_linarith -abstractProof
     have h8:i < 8↔ev p (m-x) < 0:=by
       unfold coord at hi hi';constructor
       · intro q
         have:(i:ℝ)≤7:=by exact_mod_cast (by omega:i≤7)
         grind_linarith -abstractProof
       intro q;exact_mod_cast (show (i:ℝ) < 8 by grind_linarith -abstractProof)
     have H:=k_range hs.le hs' (show |ev p (m+x)|≤1 by grind_linarith -abstractProof)
     refine .inr ⟨abs_lt.mpr ⟨by linarith («discharger»:=by clear * -;grobner -abstractProof) [h₀.1],by linarith («discharger»:=by clear * -;grobner -abstractProof) [h₀.2]⟩,
       two_pay (r:=r) (h:=decide (t%8=7)) hc fa fb ?_ h₀ ?_ ?_ hu hv hr ?_⟩
     · rw [rk_ev];exact hc8pos H.1
     · rw [pl_ev];linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1+ev p s)*hz1-hz3
     · rw [pu_ev];unfold pu;linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) (1+ev p s)*hz2+hz3
     simp only [Z,h8] at h₁;exact h₁
end Packed.Four.Fr
namespace Packed.Four.Fr
def Web (L:Deck) (w:Table):=
 ∀ i j:ℕ,∀ b:Bool,i≤ j→ j < 16→ (i=j→ b=false) →
   Tiling (job L w i j b) (seed i j b)
abbrev mid_id {i j:ℕ} {b:Bool} {m x:ℝ}
   (h:i=j→ b=false)
   (hl:i+j+(if b then (1:ℝ) else 0)≤ coord (m-x)+coord (m+x))
   (hr:coord (m-x)+coord (m+x)≤ i+j+(if b then (2:ℝ) else 1)+(if i=j then (1:ℝ) else 0)):
   let o:=(i+j+(if b then 1 else 0))/2
   (o:ℝ)≤ coord m∧coord m≤ o+1:=by
 intro o
 have h1:2*(o:ℝ)≤(i:ℝ)+j+(if b then 1 else 0):=by
   cases b<;>simp only [o,if_true,Bool.false_eq_true,if_false]<;>exact_mod_cast (by omega)
 have h2:(i:ℝ)+j+(if b then 2 else 1)+(if i=j then 1 else 0)≤2*o+2:=by
   by_cases hij:i=j
   · rw [if_pos hij,h hij]
     simp [o,h hij,hij,two_mul]
     all_goals exact_mod_cast (by omega)
   cases b<;>simp only [o,if_true,Bool.false_eq_true,if_false,if_neg hij]<;>exact_mod_cast (by omega)
 unfold coord at *
 constructor<;>grind_linarith -abstractProof
set_option maxHeartbeats 2000000 in
abbrev web_ok {L:Deck} {w:Table} {z v s:ℝ} (hL:Rated L) (hW:Web L w)
   (hz:0 < z) (hz':z≤1/10) (hv:0≤ v) (hw:v^2=1-z^2) (he:s=z+v-1)
   (hs:0 < s) (hs':s < 19/200):
   Step8 s z (K8 s) (bound w s) (shade s):=by
 intro m x u r hx hm hu hu' hr hr' ht
 have h0:=hx
 have h1:0≤ coord (m-x):=by unfold coord;linarith («discharger»:=by clear * -;grobner -abstractProof) [neg_le_abs m]
 have h2:coord (m+x)≤16:=by unfold coord;linarith («discharger»:=by clear * -;grobner -abstractProof) [le_abs_self m]
 obtain ⟨i,j,b,hij,hj,hij',hT,hi,hi',hj0,hj1,h3,h4⟩:=
   grid h1 h2 (by unfold coord;grind_linarith -abstractProof) hs hs'
 obtain ⟨ho,ho'⟩:=mid_id hij' h3 h4
 let o:=(i+j+(if b then 1 else 0))/2
 refine hW i j b hij hj hij' hT ?_
 intro t k htk hk
 obtain ⟨p,hp,hq,hz₀⟩:=htk.rep
 let l:=t.view Node.u
 let R:=t.view Node.v
 let q:=(l+R)*rat 1 2
 let X:=(R-l)*rat 1 16
 let M:=q*rat 1 8-1
 have hq':ev p q=coord m:=by
   unfold q l R;rw [mul_ev,add_ev,rat_ev,hp,hq];unfold coord;push_cast;(clear * -;grobner -abstractProof)
 have ex:ev p X=x:=by
   unfold X R l;rw [mul_ev,sub_ev,rat_ev,hp,hq];unfold coord;push_cast;(clear * -;grobner -abstractProof)
 have em:ev p M=m:=by
   unfold M;rw [sub_ev,mul_ev,rat_ev,hq',num_ev 1,coord];push_cast;(clear * -;grobner -abstractProof)
 have hQ:ev p (lines w j t.noise R 0).a≤ bound w (ev p t.noise) (m+x) r:=by
   simp only [lines,spline_ev,R,hq,← pr_of w 0 j hj0 hj1]
   exact pr_le
 have h₁:IsBound p (lines w o t.noise q) (ev p X) (bound w (ev p t.noise) m x):=by
   rw [ex];exact lines_ok _ hq' ho ho'
 unfold job at hk
 dsimp only at hk
 have H:=pay_ok (m:=M) hL (positive _ _ _ _)
   (positive _ _ _ _) hz hz' hv hw (hz₀.trans he) (ex.symm ▸ h0)
   (by rw [sub_ev,em,ex];exact hi) (by rw [sub_ev,em,ex];exact hi') hu
   (by rw [sub_ev,em,ex];exact hu') hr (by rw [add_ev,em,ex];exact hr') (by rw [ex];exact ht)
   h₁ (lines_ok (w:=w) u hp hi hi'.le) (lines_ok r hq hj0 hj1) hQ hk
 simp only [rk_ev,sub_ev,add_ev,em,ex,hz₀] at H
 exact H
end Packed.Four.Fr
namespace OrderStep
open Packed.Four.Fr
open Packed.Four
def LowTests:=
 ∀ z w:ℝ,0 < z→ z≤1/10→ 0≤ w→ w^2=1-z^2 →
   let s:=z+w-1
   ∃ (K:ℝ→ ℝ) (S P:ℝ→ ℝ→ ℝ),K 0=0∧
     (∀ x:ℝ,0≤ x→ x≤1→ 1≤ P 0 x)∧(∀ m,|m|=1→ P m 0≤0)∧
     ShadeOK s z K P S∧Step8 s z K P S
abbrev link_low {L:Deck} (hL:Rated L) (hh:ShCert refTable) (ht:Web L refTable):
   LowTests:=by
 intro z v hz hz' hv hw s
 obtain ⟨hs,hs₁,h1,h2,h3,-⟩:=zeta_env hz hz' hv hw (rfl:s=z+v-1)
 have hs':s < 19/200:=by
   have h:v < 1:=by nlinarith («discharger»:=by clear * -;grobner -abstractProof)
   unfold s
   nlinarith («discharger»:=by clear * -;grobner -abstractProof) [sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne')]
 refine ⟨K8 s,shade s,bound refTable s,K8_zero s,fun x _ _=>fromData_one input s x,
   fromData_zero input s,sh_cert hh hs hs' ?_ ?_,web_ok hL ht hz hz' hv hw rfl hs hs'⟩
 · unfold pu
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h3+(1+s)*h2
 · unfold zu
   linear_combination (norm:=(clear * -;(try apply le_of_eq);grobner -abstractProof)) h1
end OrderStep
namespace Packed.Four.Fr
lemma book_ok:Rated book:=fun i=>rays _ (Nat.mod_lt _ (by decide))
end Packed.Four.Fr
namespace Packed.Four.Fr
lemma shDone:ShCert refTable:=by
 intro i j b hij hj hj' he
 have ha:=checkSh i j hij hj hj'
 unfold shCase at ha
 have hb:=List.all_eq_true.mp ha b (by cases b<;>simp)
 have hx:¬(b && i==j)= true:=by simp;intro h e;simpa [h] using he e
 exact ⟨_,by rw [if_neg hx] at hb; exact hb⟩
end Packed.Four.Fr
namespace Packed.Four.Fr
abbrev More.atSq {i n:ℕ} (h:More i n) (j:ℕ) (b:Bool) (ha:16≤ j+n) (hb:j < 16):
   Square i j b:=by
 induction n with
 | zero=>omega
 | succ n ih=>
   rw [More] at h
   by_cases h':j=15-n
   · subst j
     cases b
     · exact h.1
     · exact h.2.1
   exact ih h.2.2 (by omega)
lemma Row.atSq {i j:ℕ} {b:Bool} (h:Row i) (hl:i≤ j) (hu:j < 16)
   (he:i=j→ b=false):Square i j b:=by
 rcases hl.eq_or_lt with e | e
 · rw [he e,← e]
   exact h.1
 exact More.atSq h.2 j b (by omega) hu
end Packed.Four.Fr
namespace Packed.Four.Fr
lemma win_all (r:∀ i:ℕ,i < 16→ Row i):Web book refTable:=by
 intro i j b hi hj he
 exact (r i (by omega)).atSq hi hj he
end Packed.Four.Fr

namespace OrderStep
open OMA.S_arxiv_2410_10147 Packed.Four
abbrev finishOrder (ha:∀ {n:ℕ} (ρ z w:ℝ),0≤ ρ→ ρ≤1→ (1-ρ)/2=z^2→ 1/10≤ z→ 10*z≤3→ 0≤ w→ w^2=1-z^2→ ∀ g:Cube n→ Bool,Ordered g→ bias g=0→ z+w-1≤2*surplus ρ g)
   (h:LowTests):HighOrder:=by
 intro n ρ z w hρ hρ' hp hz hz' hw hw' g hg hb
 rcases le_total (1/10) z with h1|h1
 · exact ha ρ z w hρ hρ' hp h1 hz' hw hw' g hg hb
 obtain ⟨K,S,P,hk,hP,h0,hsh,hst⟩:=h z w hz h1 hw hw'
 have hs:0≤ z+w-1:=by nlinarith
 have hs':z+w-1≤ z*(1-z/2):=by nlinarith only [hw',sq_nonneg (1-w)]
 have h2:=ind8 hρ hρ' hp hz h1 hs hs' hsh h0 hst hg
 rw [hb,hk] at h2
 have e:moment ρ (hc8 (z+w-1) 0) g=surplus ρ g:=by
   have e':(fun x=>hc8 (z+w-1) 0 (Real.sqrt (noise ρ g x)))=
       fun x=>Real.sqrt (noise ρ g x)-noise ρ g x:=by
     funext x
     simp [hc8,Real.sq_sqrt (noise_nonneg hρ hρ' g x)]
   rw [moment,e',avg_sub,mean_post]
   rfl
 rw [e] at h2
 obtain ⟨hx,hx'⟩:=first_bounds hg
 rw [hb,abs_zero,zero_add] at hx'
 exact (le_mul_of_one_le_right hs (hP _ hx hx')).trans h2
open Packed.Four.Fr
end OrderStep
end HalfOrder
open HalfOrder HalfOrder.Packed.Four HalfOrder.Packed.Four.Fr HalfOrder.OrderStep
theorem OMA.solution:type_of% @OMA.S_arxiv_2410_10147.main:=by
 apply both_stab
 apply finishOrder (Middle.middle_order Middle.allMid)
 apply link_low book_ok shDone
 apply win_all
 intro i hi
 interval_cases i
 · exact q0
 · exact q1
 · exact q2
 · exact q3
 · exact q4
 · exact q5
 · exact q6
 · exact q7
 · exact q8
 · exact q9
 · exact q10
 · exact q11
 · exact q12
 · exact q13
 · exact q14
 · exact q15
