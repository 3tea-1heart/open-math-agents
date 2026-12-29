import OMAStatements.S_mo_307095
import Mathlib

-- Problem: mo-307095
-- Upstream: https://mathoverflow.net/questions/307095
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_307095
open OMA.S_mo_307095

theorem add_neg_self {G : Type} (g : AbGroup G) (a : G) : g.add a (g.neg a) = g.zero :=
  (g.add_comm _ _).trans (g.add_left_neg _)

theorem cob_succ (X : CochainComplex) (n : Int) (x : X.obj (n+1)) :
    IsCoboundary X (n+1) x ↔ ∃ y, (X.d n).toFun y = x := by
  unfold IsCoboundary
  generalize_proofs h
  revert h
  rw [Int.add_sub_cancel]
  exact fun _ => .rfl

theorem cob_zero (X : CochainComplex) (n : Int) : IsCoboundary X n (X.ab n).zero := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  exact (cob_succ X m _).2 ⟨_, (X.d m).map_zero⟩

theorem van (X : CochainComplex) (n : Int)
    (h : ∀ x, (X.d n).toFun x = (X.ab (n+1)).zero → x = (X.ab n).zero) : VanishesH X n :=
  fun x hx => h x hx ▸ cob_zero X n

theorem not_match {A I B : CochainComplex} {p : ChainMap A I} {q : ChainMap I B} {n : Int}
    (hi : NonzeroH I n) (hb : VanishesH B n) : ¬ HImageMatches A I B p q n := fun h =>
  let ⟨x, hx, hn⟩ := hi
  hn (h.2 x hx (hb _ (by rw [IsCocycle, ← q.comm, hx, (q.f _).map_zero])))

def bitHom (b c : Bool) : AbHom (p1Ab (fun _ => b) 0) (p1Ab (fun _ => c) 0) := by
  cases b <;> cases c <;> exact ⟨fun x => by first | exact x | exact (0 : Int) | exact (), fun _ _ => rfl, rfl⟩

theorem bit_sub (b : Bool) (h : b = false) (x y : p1Obj (fun _ => b) 0) : x = y := by
  subst b; rfl

theorem bit_exact (b c d : Bool) (h : c = (b || d) ∧ (b && d) = false) :
    (∀ x y, (bitHom b c).toFun x = (bitHom b c).toFun y → x = y) ∧
    (∀ z, ∃ a, (bitHom c d).toFun a = z) ∧
    (∀ a, (bitHom c d).toFun a = (p1Ab (fun _ => d) 0).zero ↔ ∃ k, (bitHom b c).toFun k = a) := by
  obtain ⟨rfl, h⟩ := h
  refine ⟨fun x y e => ?_, fun z => ⟨(bitHom d _).toFun z, ?_⟩,
    fun a => ⟨fun e => ⟨(bitHom _ b).toFun a, ?_⟩, fun ⟨k, e⟩ => e ▸ ?_⟩⟩ <;>
    cases b <;> cases d <;> first | rfl | exact e | exact e.symm | cases h

theorem bit_sq (b c d : Bool) (h : (b && c && d) = false) (x : p1Obj (fun _ => b) 0) :
    (bitHom c d).toFun ((bitHom b c).toFun x) = (p1Ab (fun _ => d) 0).zero := by
  cases b <;> cases c <;> cases d <;> first | rfl | cases h

def cx (a : Int → Bool) (h : ∀ n, (a n && a (n+1) && a (n+1+1)) = false) : CochainComplex :=
  ⟨p1Obj a, p1Ab a, fun n => bitHom (a n) (a (n+1)), fun n x => bit_sq _ _ _ (h n) x⟩

end OMA.Aux_mo_307095

open OMA.S_mo_307095 OMA.Aux_mo_307095 in
theorem OMA.solution : type_of% @OMA.S_mo_307095.main := by
  refine ⟨fun K A I B C u p q v n h1 h2 => ?_,
    ⟨⟨fun _ => bitHom _ _, ?_⟩, ⟨fun _ => bitHom _ _, ?_⟩, ⟨fun _ => bitHom _ _, ?_⟩, ⟨fun _ => bitHom _ _, ?_⟩,
      ?_, ?_, van _ _ fun _ h => h, ?_, ?m, ?_, ?_, not_match (?_ : NonzeroH p1I 1) ?_⟩,
    ⟨cx (fun n => n != n) (by simp), p1K, p1K, cx (fun n => n == -1 || n == 0) (by simp),
      cx (· == -1) (by simp), ⟨fun _ => bitHom _ _, ?_⟩, ⟨fun _ => bitHom _ _, ?_⟩,
      ⟨fun _ => bitHom _ _, ?_⟩, ⟨fun _ => bitHom _ _, ?_⟩, ?_, ?_,
      fun k hk => van _ _ fun _ _ => bit_sub _ (by simp [hk]) _ _,
      fun k hk => van _ _ fun x h => if e : k = -1 then by subst e; exact h else bit_sub _ (by simp [hk, e]) _ _,
      ?_, not_match (?_ : NonzeroH p1K 0) ?_⟩⟩
  · have hs : VanishesH K (n+1) → ∀ y, IsCocycle I n y → ∃ x, IsCocycle A n x ∧ (p.f n).toFun x = y := by
      intro hk y hy
      obtain ⟨a, ha⟩ := (h1 n).2.1 y
      obtain ⟨k, hk'⟩ := ((h1 (n+1)).2.2 ((A.d n).toFun a)).1 (by rw [p.comm, ha]; exact hy)
      obtain ⟨b, hb⟩ := (cob_succ K n k).1 (hk k ((h1 (n+1+1)).1 _ _ (by rw [u.comm, hk', A.d_sq, (u.f _).map_zero])))
      refine ⟨(A.ab n).add a ((u.f n).toFun ((K.ab n).neg b)), ?_, ?_⟩
      · rw [IsCocycle, (A.d n).map_add, ← u.comm, ← hk', ← hb, ← (u.f _).map_add, ← (K.d n).map_add,
          add_neg_self, (K.d n).map_zero, (u.f _).map_zero]
      · rw [(p.f n).map_add, ha, ((h1 n).2.2 _).2 ⟨_, rfl⟩, (I.ab n).add_zero]
    have hi : VanishesH C (n-1) → HInjective I B q n := by
      intro hc x _ hx
      obtain ⟨m, rfl⟩ : ∃ m, n = m+1+1 := ⟨n-2, by omega⟩
      rw [Int.add_sub_cancel] at hc
      obtain ⟨b, hb⟩ := (cob_succ B _ _).1 hx
      obtain ⟨c, hc⟩ := (cob_succ C _ _).1 (hc ((v.f _).toFun b)
        (by rw [IsCocycle, ← v.comm, hb]; exact ((h2 _).2.2 _).2 ⟨_, rfl⟩))
      obtain ⟨a, ha⟩ := (h2 m).2.1 ((C.ab m).neg c)
      obtain ⟨i, hi⟩ := ((h2 (m+1)).2.2 ((B.ab _).add b ((B.d m).toFun a))).1 (by
        rw [(v.f _).map_add, v.comm, ha, ← hc, ← (C.d m).map_add, add_neg_self, (C.d m).map_zero])
      refine (cob_succ I _ _).2 ⟨i, (h2 _).1 _ _ ?_⟩
      rw [q.comm, hi, (B.d _).map_add, B.d_sq, (B.ab _).add_zero, hb]
    refine ⟨fun hk y hy => ?_, hi, fun hk hc => ⟨fun y hy => ?_, hi hc⟩⟩
    all_goals
      obtain ⟨a, h, rfl⟩ := hs hk y hy
      exact ⟨a, h, by rw [CohomEq, add_neg_self]; exact cob_zero _ _⟩
  case m =>
    intro h
    obtain ⟨a, ha, _, e⟩ := h.1 (1 : Int) rfl
    obtain rfl : a = (0 : Int) := ha
    cases (show (0 : Int) = -1 from e)
  all_goals first
    | exact ⟨(1 : Int), rfl, fun ⟨_, h⟩ => zero_ne_one (α := Int) h⟩
    | exact fun x _ => ⟨x, rfl⟩
    | (intro n; first
        | exact bit_exact _ _ _ (by rw [Bool.eq_iff_iff]; simp <;> omega)
        | (intro x
           rcases (by omega : n < -2 ∨ 1 < n ∨ n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1) with h | h | rfl | rfl | rfl | rfl
           all_goals first | rfl | exact bit_sub _ (by simp; omega) _ _))
