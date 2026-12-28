import OMAReductions.R_opg_adams_conjecture_R1

open OMA.S_opg_adams_conjecture List Set Nat

/-!
# Proof of `opg-adams-conjecture.R1.H1`

Proves Ádám's conjecture for tournaments containing a vertex `b` on a directed cycle that has
in-degree 1 or out-degree 1.

- If `b` has unique in-neighbor `a`, reversing `a → b` makes `b` a source (`∀ x, ¬ adj' x b`).
  Every vertex appearing in a directed cycle `l.zip (l.rotate 1)` has both an incoming arc and
  an outgoing arc in the cycle, so no cycle in the reversed tournament can visit `b`, nor can it
  use the new arc `(b, a)`. Hence `cycles (reverse adj a b) ⊆ cycles adj`, and the given cycle
  `C` through `b` is strictly lost.
- Symmetrically, if `b` has unique out-neighbor `c`, reversing `b → c` makes `b` a sink
  (`∀ y, ¬ adj' b y`), so again `cycles (reverse adj b c) ⊂ cycles adj`.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/27683 by @ppleskov

namespace P


lemma mz {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ l.zip (l.rotate 1)) :
    (∃ q ∈ l.zip (l.rotate 1), q.2 = p.1) ∧ ∃ q ∈ l.zip (l.rotate 1), q.1 = p.2 := by
  rw [mem_iff_getElem] at hp
  obtain ⟨i, hi, hpi⟩ := hp
  have hlen : (l.zip (l.rotate 1)).length = l.length := by
    rw [length_zip, length_rotate, min_self]
  have hpos : 0 < l.length := by omega
  have hi_l : i < l.length := by omega
  have hp1 : p.1 = l[i]'hi_l := by
    simpa [getElem_zip] using (congrArg Prod.fst hpi).symm
  have hp2 : p.2 = l[(i + 1) % l.length]'(mod_lt _ hpos) := by
    simpa [getElem_zip, getElem_rotate] using (congrArg Prod.snd hpi).symm
  constructor
  · let j : ℕ := (i + l.length - 1) % l.length
    have hj_l : j < l.length := mod_lt _ hpos
    have hj_zip : j < (l.zip (l.rotate 1)).length := by omega
    refine ⟨(l.zip (l.rotate 1))[j]'hj_zip, getElem_mem hj_zip, ?_⟩
    rw [getElem_zip, getElem_rotate, hp1]
    dsimp only
    congr 1
    have hmod : (j + 1) % l.length = i := by
      dsimp [j]
      rw [mod_add_mod]
      have hadd : i + l.length - 1 + 1 = i + l.length := by omega
      rw [hadd, add_mod_right, mod_eq_of_lt hi_l]
    exact hmod
  · let j : ℕ := (i + 1) % l.length
    have hj_l : j < l.length := mod_lt _ hpos
    have hj_zip : j < (l.zip (l.rotate 1)).length := by omega
    refine ⟨(l.zip (l.rotate 1))[j]'hj_zip, getElem_mem hj_zip, ?_⟩
    rw [getElem_zip, hp2]

end P

namespace P
open OMA.S_opg_adams_conjecture

lemma drop {n : ℕ} (r s : Fin n → Fin n → Prop) (b : Fin n)
    (avoid : (∀ x, ¬ s x b) ∨ (∀ x, ¬ s b x))
    (same : ∀ x y, s x y → x ≠ b → y ≠ b → r x y)
    {C : Finset (Fin n × Fin n)} (hC : C ∈ cycles r)
    {p : Fin n × Fin n} (hp : p ∈ C) (hb : p.1 = b ∨ p.2 = b) :
    (cycles s).ncard < (cycles r).ncard := by
  have away {l : List (Fin n)} (hl : ∀ q ∈ l.zip (l.rotate 1), s q.1 q.2)
      {q} (hq : q ∈ l.zip (l.rotate 1)) : q.1 ≠ b ∧ q.2 ≠ b := by
    rcases avoid with hi | ho
    · obtain ⟨v, hv, he⟩ := (mz hq).1
      have h₃ := hl v hv
      have h₄ := hl q hq
      grind
    · obtain ⟨v, hv, he⟩ := (mz hq).2
      have h₃ := hl v hv
      have h₄ := hl q hq
      grind
  have sub : cycles s ⊆ cycles r := by
    rintro D ⟨l, hd, hn, hl, rfl⟩
    exact ⟨l, hd, hn, fun q hq => same _ _ (hl q hq) (away hl hq).1 (away hl hq).2, rfl⟩
  have no : C ∉ cycles s := by
    rintro ⟨l, _, _, hl, he⟩
    rw [he, List.mem_toFinset] at hp
    exact hb.elim (away hl hp).1 (away hl hp).2
  exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨sub, fun h => no (h ▸ hC)⟩) (toFinite _)
end P

theorem OMA.solution : OMA.R_opg_adams_conjecture_R1.H1 := by
  intro n adj hirr _ _ ⟨b, ⟨C, hC, p, hp, hpb⟩, hdeg⟩
  rcases hdeg with ⟨a, ha⟩ | ⟨c, hc⟩
  · have hab : adj a b := (ha a).mpr rfl
    have hn : a ≠ b := by rintro rfl; exact hirr _ hab
    have hi : ∀ x, ¬ reverse adj a b x b := by
      intro x hx
      rcases hx with ⟨hx, hn'⟩ | ⟨rfl, h⟩
      · exact hn' ⟨(ha x).mp hx, rfl⟩
      · exact hn h.symm
    refine ⟨a, b, hab, P.drop adj _ b (Or.inl hi) ?_ hC hp (Or.inl hpb)⟩
    intro x y h hx hy
    exact h.elim And.left (fun h => (hx h.1).elim)
  · have hbc : adj b c := (hc c).mpr rfl
    have hn : b ≠ c := by rintro rfl; exact hirr _ hbc
    have ho : ∀ y, ¬ reverse adj b c b y := by
      intro y hy
      rcases hy with ⟨hy, hn'⟩ | ⟨h, rfl⟩
      · exact hn' ⟨rfl, (hc y).mp hy⟩
      · exact hn h
    refine ⟨b, c, hbc, P.drop adj _ b (Or.inr ho) ?_ hC hp (Or.inl hpb)⟩
    intro x y h hx hy
    exact h.elim And.left (fun h => (hy h.2).elim)
