import OMAStatements.S_oeis_a212731

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/62d7e2ef2e840ce5eea183ac155ffbe095a4499a/proofs/oeis-a212731.lean

open Fintype Fin Finset OMA.S_oeis_a212731
def g:ℕ→ℤ→ℤ|0,m=>if 0 < m then 1 else 0|L+1,m=>g L m+g L (m-1)+g L (m-2)
def W (L:ℕ)(i:Fin 2)(x:Fin (L+2)→Fin 3):=∑ t with i.1≤t.1∧t.1 < i+(L+1),(x t).1
lemma C L:∀ b:ℤ,#{x|∀ i,W L i x < b}=g L b+3*g L (b-1)+5*g L (b-2):=by
  induction L <;> intro b
  · rw [natCast_card_filter,←(finTwoArrowEquiv _).symm.sum_comp]
    simp [-sum_boole,W,sum_filter,g,sum_prod_type,sum_univ_three]
    grind
  next L h =>
    let e:=insertNthEquiv (fun _↦Fin 3) (1:Fin (L+3))
    have k x i:W (L+1) i (e x)=x.1+W L i x.2:=by
      simp [W,sum_filter,e,sum_univ_succAbove _ (1:Fin (L+3))]
      grind [succAbove,lt_def,val_one]
    rw [natCast_card_filter,←e.sum_comp,sum_prod_type]
    simp [-forall_fin_two,k,←lt_sub_iff_add_lt',h,g,sum_univ_three]
    grind
lemma R L:∀ m,g L m+g L (2*L+1-m)=3^L∧(m+1)*g L (m+2)=(L+1)*(g L (m+1)+g L m)+(m-1-2*L)*g L (m-1):=by
  induction L<;>simp [g]<;>grind
noncomputable def p (L:ℕ):ℝ:=1-2*g L L/3^L
lemma A k:a (k+1)=3^(2*k+1)*(9-2*p (2*k+1)-15*p (2*k+2))/2:=by
  have:_=(a (k+1):ℤ):=(C (2*k+1) ↑(2*k+2)).symm.trans (congrArg (Nat.cast∘card) (filter_congr fun x _=>⟨fun h i j=>mod_cast h ⟨i,by grind⟩,fun h i=>mod_cast h ⟨i,by grind⟩ (by grind)⟩))
  unfold p
  field_simp
  norm_cast
  grind [g,R (2*k+1) (2*k+1)]
lemma P L:p (L+2)=((2*L+3)*p (L+1)+(L+1)*p L)/(3*(L+2)):=by
  unfold p
  field_simp
  norm_cast
  grind [g,R L L,R L (L-1)]
theorem OMA.solution : type_of% @OMA.S_oeis_a212731.main := by
  have B L:0≤p L∧0≤p (L+1)∧(L+2)*(p L+3*p (L+1))^3≤16:=by
    induction L
    · norm_num [p,g]
    next L h =>
      rw [P]
      generalize p (L+1)=x,p L=z at *
      have ⟨h,i,j⟩:=h
      use i,by positivity,j.trans' (sub_nonneg.1 ?_)
      push_cast
      field_simp
      ring_nf
      positivity
  refine ⟨?_,Asymptotics.isLittleO_iff.2 fun c h=>Filter.eventually_atTop.2 ⟨⌈8/c^3⌉₊+1,?_⟩⟩
  · rintro (_|_|_|_|k) h<;>simp at h
    rify
    simp [A,P,mul_add]
    field_simp
    ring
  rintro (_|n) t <;> simp at t
  have ⟨i,j,k⟩:=B (2*n+1)
  field_simp at t
  simp at k
  have:p (2*n+1)+3*p (2*n+2)≤c:=le_of_pow_le_pow_left₀ three_ne_zero h.le (by nlinarith [pow_pos h 3])
  simp [A,abs_le,pow_succ,pow_mul]
  constructor <;> nlinarith [show (9:ℝ)^n > 0 by simp]
