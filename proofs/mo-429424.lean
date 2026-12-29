import OMAStatements.S_mo_429424
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  intro S T
  refine ⟨{ toFun := fun p => ⟨(p.1.1, p.1.1*p.1.2+1), p.2.1, p.2.2.2, by
              intro h; exact mul_ne_zero p.2.1 p.2.2.1 (by linear_combination h)⟩
            invFun := fun q => ⟨(q.1.1, (q.1.2-1)/q.1.1), q.2.1, by
              have := q.2.2.2; have h1 : q.1.2 - 1 ≠ 0 := sub_ne_zero.mpr this
              exact div_ne_zero h1 q.2.1, by
              have := q.2.1; field_simp; simpa using q.2.2.1⟩
            left_inv := ?_
            right_inv := ?_ }, fun p => rfl⟩
  · intro p
    apply Subtype.ext
    have := p.2.1
    refine Prod.ext rfl ?_
    show (p.1.1*p.1.2+1-1)/p.1.1 = p.1.2
    field_simp
    ring
  · intro q
    apply Subtype.ext
    have := q.2.1
    refine Prod.ext rfl ?_
    show q.1.1 * ((q.1.2-1)/q.1.1) + 1 = q.1.2
    field_simp
    ring
