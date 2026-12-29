import OMAReductions.R_mo_506971_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

section

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1
open private Atom Domain atomHolds tag node flag code from OMAReductions.R_mo_506971_R1_H2_R1

variable {L : List ℕ} {R S : Relations ℕ L} {E : Domain R ≃ Domain S}

private theorem flagAtom {n : ℕ} (x : Fin n → ℕ) (p : Atom L n) :
    flag (node R x) (Sum.inl (tag L ⟨n, p⟩)) ↔ atomHolds R x p := by
  refine ⟨?_, fun h => ⟨n, x, p, rfl, rfl, h⟩⟩
  rintro ⟨m, y, q, hxy, htag, h⟩
  cases (tag L).injective (Sum.inl.inj htag)
  obtain ⟨d, hd, rfl⟩ := node_compare.mp hxy.symm
  rcases p with ⟨i, j⟩ | ⟨i, t⟩
  exacts [congrArg d h, (hd i _).mp h]

private theorem fixesLabels (hE : PreservesRelations (code R) (code S) E) (n : ℕ) :
    E (Sum.inl n) = Sum.inl n := by
  induction n with
  | zero => exact (hE 0 fun _ => Sum.inl 0).mp rfl
  | succ n ih =>
    obtain ⟨k, hk, hk'⟩ := (hE 1 ![Sum.inl n, Sum.inl (n + 1)]).mp ⟨n, rfl, rfl⟩
    cases Sum.inl.inj (ih.symm.trans hk)
    exact hk'

private theorem extendLeft (hE : PreservesRelations (code R) (code S) E)
    {n : ℕ} {x y : Fin n → ℕ} (hxy : E (node R x) = node S y) (a : ℕ) :
    ∃ b, E (node R (Fin.cons a x)) = node S (Fin.cons b y) := by
  obtain ⟨m, y', b, hy, hb⟩ := (hE 3 ![node R x, node R (Fin.cons a x)]).mp ⟨n, x, a, rfl, rfl⟩
  obtain rfl : n = m := congrArg Sigma.fst (Sum.inr.inj (hxy.symm.trans hy))
  obtain ⟨d, hd, rfl⟩ := node_compare.mp (hy.symm.trans hxy)
  exact ⟨d b, hb.trans (node_compare.mpr ⟨d, hd, Fin.comp_cons d b y'⟩)⟩

theorem OMA.solution : OMA.R_mo_506971_R1_H2_R1.H1 :=
by
  intro L R
  have lift (S : Relations ℕ L) (E : Domain R ≃ Domain S)
      (hE : PreservesRelations (code R) (code S) E) {k : ℕ} (u : Fin k → ℕ) :
      ∃ v, E (node R u) = node S v ∧ ∃ e : ℕ ≃ ℕ, PreservesRelations R S e ∧ e ∘ u = v := by
    obtain ⟨v, hv⟩ : ∃ v : Fin k → ℕ, E (node R u) = node S v := by
      induction u using Fin.consInduction with
      | elim0 => exact ⟨Fin.elim0, (hE 2 fun _ => node R Fin.elim0).mp rfl⟩
      | cons a x ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨b, hb⟩ := extendLeft hE hy a
        exact ⟨_, hb⟩
    refine ⟨v, hv, ?_⟩
    have hE' : PreservesRelations (code S) (code R) E.symm := fun i v => by
      simpa [Function.comp_def] using (hE i (E.symm ∘ v)).symm
    let T := {p : Σ n, Fin n → ℕ × ℕ // E (node R (Prod.fst ∘ p.2)) = node S (Prod.snd ∘ p.2)}
    have step (m : ℕ) (p : T) : ∃ q : T, Set.range p.1.2 ⊆ Set.range q.1.2 ∧
        (∃ b, (m, b) ∈ Set.range q.1.2) ∧ ∃ a, (a, m) ∈ Set.range q.1.2 := by
      obtain ⟨⟨n, z⟩, h⟩ := p
      obtain ⟨b, hb⟩ := extendLeft hE h m
      obtain ⟨a, ha⟩ := extendLeft hE' (E.symm_apply_eq.mpr hb.symm) m
      refine ⟨⟨⟨_, Fin.cons (a, m) (Fin.cons (m, b) z)⟩, by
        simpa only [Fin.comp_cons] using (E.symm_apply_eq.mp ha).symm⟩, ?_, ⟨b, 1, rfl⟩, a, 0, rfl⟩
      simp only [Fin.range_cons]
      exact fun _ h => .inr (.inr h)
    choose f hf using step
    let p : ℕ → T := Nat.rec ⟨⟨k, fun i => (u i, v i)⟩, hv⟩ f
    have mono : Monotone fun n => Set.range (p n).1.2 :=
      monotone_nat_of_le_succ fun n => (hf n (p n)).1
    let G (a b : ℕ) := ∃ n, (a, b) ∈ Set.range (p n).1.2
    have atom {n x y} (h : E (node R x) = node S y) (a : Atom L n) :
        atomHolds R x a ↔ atomHolds S y a := by
      rw [← flagAtom x, ← flagAtom y, ← h, ← fixesLabels hE (tag L ⟨n, a⟩)]
      exact hE 4 ![node R x, Sum.inl (tag L ⟨n, a⟩)]
    have eq_iff {a b c d} : G a b → G c d → (a = c ↔ b = d) := by
      rintro ⟨n, hn⟩ ⟨m, hm⟩
      obtain ⟨i, hi⟩ := mono (le_max_left n m) hn
      obtain ⟨j, hj⟩ := mono (le_max_right n m) hm
      simpa [atomHolds, hi, hj] using atom (p (max n m)).2 (.inl (i, j))
    choose g hg using fun a => show ∃ b, G a b from (hf a (p a)).2.1.imp fun _ h => ⟨a + 1, h⟩
    choose g' hg' using fun b => show ∃ a, G a b from (hf b (p b)).2.2.imp fun _ h => ⟨b + 1, h⟩
    refine ⟨⟨g, g', fun a => (eq_iff (hg' _) (hg a)).mpr rfl,
      fun b => (eq_iff (hg _) (hg' b)).mp rfl⟩, fun i t => ?_,
      funext fun j => (eq_iff (hg _) ⟨0, j, rfl⟩).mp rfl⟩
    choose N hN using fun j => hg (t j)
    choose l hl using fun j => mono (Finset.le_sup (Finset.mem_univ j)) (hN j)
    simpa [atomHolds, Function.comp_def, hl] using atom (p (Finset.univ.sup N)).2 (.inr ⟨i, l⟩)
  refine ⟨fun E hE => ?_, fun S ⟨E, hE⟩ => ?_⟩
  · rintro (n | ⟨n, ⟨x⟩⟩)
    · exact fixesLabels hE n
    · obtain ⟨y, hy, he⟩ := lift R E hE x
      exact hy.trans (node_compare.mpr he).symm
  · obtain ⟨_, _, e, he, _⟩ := lift S E hE Fin.elim0
    exact ⟨e, he⟩

end
