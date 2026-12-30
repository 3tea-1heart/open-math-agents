import OMAStatements.S_e_det_dyn_conn
import Mathlib

namespace OMA.S_e_det_dyn_conn

variable {n : ℕ} {G : DynGraph n} {S : DSUState n}

lemma cs {x y : Fin n} (h : Connected G x y) : Connected G y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact .head ((G.symm _ _).trans e) ih

lemma ins (u v : Fin n) {x y : Fin n} (h : Connected G x y) : Connected (G.insertEdge u v) x y :=
  Relation.ReflTransGen.mono (fun x y e => by
    have : x ≠ y := by rintro rfl; simp [G.irrefl] at e
    simp [DynGraph.insertEdge, this, e]) _ _ h

lemma ic (u v : Fin n) : Connected (G.insertEdge u v) u v := by
  by_cases h : u = v
  · rw [h]; exact .refl
  · exact .single (by simp [DynGraph.insertEdge, h])

lemma adj_ins {u v : Fin n} {P : Fin n → Fin n → Prop} (h₁ : ∀ x y, G.adj x y = true → P x y)
    (h₂ : P u v) (h₃ : P v u) (x y) (e : (G.insertEdge u v).adj x y = true) : P x y := by
  simp [DynGraph.insertEdge] at e
  rcases e.2 with (e | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  exacts [h₁ _ _ e, h₂, h₃]

lemma ins_iff {u v : Fin n} (e : Connected G u v) (a b) :
    Connected (G.insertEdge u v) a b ↔ Connected G a b :=
  ⟨Relation.reflTransGen_closed (adj_ins (fun _ _ k => .single k) e (cs e)) a b, ins u v⟩

lemma del_iff {u v : Fin n} (e : Connected (G.deleteEdge u v) u v) (a b) :
    Connected (G.deleteEdge u v) a b ↔ Connected G a b :=
  ⟨Relation.ReflTransGen.mono (fun _ _ k => (Bool.and_eq_true_iff.1 k).1) a b,
    Relation.reflTransGen_closed (fun x y k => by
      by_cases m : x = u ∧ y = v ∨ x = v ∧ y = u
      · rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [e, cs e]
      · exact .single (by simp [DynGraph.deleteEdge, k]; tauto)) a b⟩

lemma walk (p : Fin n → Fin n) (f : ℕ) (u : Fin n) : (findRootFuel p f u).1 = p^[f] u := by
  induction f generalizing u with
  | zero => rfl
  | succ f ih =>
    rw [findRootFuel]
    split_ifs with h
    exacts [(Function.iterate_fixed h _).symm, ih _]

structure Sz (S : DSUState n) : Prop where
  pos : ∀ u, 1 ≤ S.sz u
  le : ∀ u, S.sz u ≤ n
  dbl : ∀ u, S.parent u ≠ u → 2 * S.sz u ≤ S.sz (S.parent u)

structure Inv (G : DynGraph n) (S : DSUState n) : Prop extends Sz S where
  sum : ∑ r with S.parent r = r, S.sz r = n
  con : ∀ u, Connected G u (S.find u).1
  adj : ∀ u v, G.adj u v = true → (S.find u).1 = (S.find v).1

lemma fix {y : Fin n} (h : S.parent y = y) : (S.find y).1 = y :=
  (walk _ _ _).trans (Function.iterate_fixed h _)

lemma big (h : Sz S) (u : Fin n) :
    ∀ k, S.parent (S.parent^[k] u) ≠ S.parent^[k] u → 2 ^ k ≤ S.sz (S.parent^[k] u)
  | 0, _ => h.pos u
  | k + 1, e => by
    rw [Function.iterate_succ_apply'] at e ⊢
    have e' : S.parent (S.parent^[k] u) ≠ S.parent^[k] u := fun a => e (by rw [a, a])
    have := big h u k e'
    have := h.dbl _ e'
    rw [pow_succ]
    omega

lemma root (h : Sz S) (u : Fin n) : S.parent (S.find u).1 = (S.find u).1 := by
  rw [DSUState.find, walk]
  by_contra e
  exact Nat.lt_two_pow_self.not_ge ((big h u n e).trans (h.le _))

lemma fp (h : Sz S) (u : Fin n) : (S.find (S.parent u)).1 = (S.find u).1 := by
  have := root h u
  simp only [DSUState.find, walk] at this ⊢
  rwa [← Function.iterate_succ_apply, Function.iterate_succ_apply']

lemma cost (h : Sz S) (f : ℕ) (u : Fin n) :
    2 ^ (findRootFuel S.parent f u).2 * S.sz u ≤ S.sz (S.parent^[f] u) := by
  induction f generalizing u with
  | zero => simp [findRootFuel]
  | succ f ih =>
    simp only [findRootFuel]
    split_ifs with e
    · simp [Function.iterate_fixed e]
    · refine le_trans ?_ (ih _)
      rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (h.dbl u e)

lemma hops (h : Sz S) (u v : Fin n) : (S.find u).2 + (S.find v).2 + 1 ≤ 2 * Nat.log 2 n + 1 := by
  have a : ∀ w, (S.find w).2 ≤ Nat.log 2 n := fun w => Nat.le_log_of_pow_le one_lt_two
    ((Nat.le_mul_of_pos_right _ (h.pos w)).trans ((cost h n w).trans (h.le _)))
  have := a u
  have := a v
  omega

lemma link (h : Inv G S) {u v a b : Fin n} (ha : S.parent a = a) (hb : S.parent b = b) (hne : a ≠ b)
    (hs : S.sz a ≤ S.sz b) (hc : Connected (G.insertEdge u v) a b)
    (hr : ∀ f : Fin n → Fin n, f a = f b → f (S.find u).1 = f (S.find v).1) :
    let T : DSUState n := ⟨fun x => if x = a then b else S.parent x,
      fun x => if x = b then S.sz b + S.sz a else S.sz x⟩
    Inv (G.insertEdge u v) T := by
  intro T
  have hab : S.sz b + S.sz a ≤ n :=
    (Finset.add_le_sum (f := S.sz) (fun _ _ => Nat.zero_le _) (by simp [hb]) (by simp [ha])
      hne.symm).trans_eq h.sum
  have sz : Sz T := by
    refine ⟨fun x => ?_, fun x => ?_, fun x e => ?_⟩
    · have := h.pos x
      have := h.pos b
      dsimp [T]
      split_ifs <;> omega
    · have := h.le x
      dsimp [T]
      split_ifs <;> omega
    · dsimp [T] at e ⊢
      by_cases hx : x = a
      · simp [hx, hne]
        omega
      · simp only [hx, ↓reduceIte] at e ⊢
        have := h.dbl x e
        rw [if_neg (show x ≠ b from fun k => e (k ▸ hb))]
        split_ifs with k
        · rw [k] at this
          omega
        · exact this
  have k : ∀ y, (T.find (S.parent y)).1 = (T.find y).1 := fun y => by
    by_cases e : y = a
    · rw [e, ha]
    · rw [← fp sz y]
      simp [T, e]
  have key x : (T.find x).1 = if (S.find x).1 = a then b else (S.find x).1 := by
    have e : (T.find (S.find x).1).1 = (T.find x).1 := by
      rw [show (S.find x).1 = S.parent^[n] x from walk _ _ _]
      exact congrFun (Function.iterate_invariant (g := fun y => (T.find y).1) (funext k) n) x
    rw [← e]
    split_ifs with r
    · rw [r, ← fp sz a, show T.parent a = b from if_pos rfl]
      exact fix ((if_neg hne.symm).trans hb)
    · exact fix ((if_neg r).trans (root h.toSz x))
  have sum : ∑ r with T.parent r = r, T.sz r = n := by
    have e : ({x | T.parent x = x} : Finset _) = ({x | S.parent x = x} : Finset _).erase a := by
      ext x
      by_cases hx : x = a <;> simp [T, hx, hne.symm]
    have e' : T.sz = fun x => S.sz x + if x = b then S.sz a else 0 := by
      funext x
      dsimp [T]
      split_ifs with r <;> simp [r]
    rw [e, e', Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (by simp [hne.symm, hb]),
      Finset.sum_erase_add _ _ (by simp [ha]), h.sum]
  have con x : Connected (G.insertEdge u v) x (T.find x).1 := by
    rw [key]
    refine (ins u v (h.con x)).trans ?_
    split_ifs with r
    exacts [r ▸ hc, .refl]
  have he := hr (fun r => if r = a then b else r) (by simp)
  exact ⟨sz, sum, con, adj_ins (fun x y e => by rw [key, key, h.adj x y e])
    (by rw [key, key, he]) (by rw [key, key, he])⟩

lemma us (h : Inv G S) (u v : Fin n) :
    Inv (G.insertEdge u v) (S.union u v).1 ∧ (S.union u v).2 ≤ 2 * Nat.log 2 n + 1 := by
  have c := (cs (ins u v (h.con u))).trans ((ic u v).trans (ins u v (h.con v)))
  have ru := root h.toSz u
  have rv := root h.toSz v
  have hc := hops h.toSz u v
  unfold DSUState.union
  dsimp only
  split_ifs with e l
  · exact ⟨⟨h.toSz, h.sum, fun x => ins u v (h.con x),
      adj_ins h.adj e e.symm⟩, hc⟩
  · exact ⟨link h ru rv e l c (fun _ k => k), hc⟩
  · exact ⟨link h rv ru (Ne.symm e) (by omega) (cs c) (fun _ k => k.symm), hc⟩

lemma qs (h : Inv G S) (u v : Fin n) :
    ((S.query u v).1 = true ↔ Connected G u v) ∧ (S.query u v).2 ≤ 2 * Nat.log 2 n + 1 := by
  refine ⟨beq_iff_eq.trans ⟨fun e => (h.con u).trans (e ▸ cs (h.con v)), fun c => ?_⟩, ?_⟩
  · induction c with
    | refl => rfl
    | tail _ e ih => exact ih.trans (h.adj _ _ e)
  · exact hops h.toSz u v

lemma run (σ : List (IncOp n)) : ∀ G S, Inv G S → Inv (applyIncGraph G σ) (runDSU G S σ).1 ∧
    (runDSU G S σ).2.2 ∧ (runDSU G S σ).2.1 ≤ 2 * Nat.log 2 n + 1 := by
  induction σ with
  | nil => exact fun _ _ h => ⟨h, trivial, Nat.zero_le _⟩
  | cons o _ ih =>
    intro G S h
    cases o with
    | insert u v =>
      have ⟨a, b⟩ := us h u v
      have ⟨c, d, e⟩ := ih _ _ a
      exact ⟨c, d, max_le b e⟩
    | query u v =>
      have ⟨a, b⟩ := qs h u v
      have ⟨c, d, e⟩ := ih _ _ h
      exact ⟨c, ⟨a, d⟩, max_le b e⟩

lemma init (n : ℕ) : Inv (DynGraph.empty n) (DSUState.init n) :=
  ⟨⟨fun _ => le_rfl, fun u => u.pos, fun _ e => absurd rfl e⟩, by simp [DSUState.init],
    fun u => by rw [fix (S := DSUState.init n) (y := u) rfl]; exact .refl, fun _ _ e => nomatch e⟩

end OMA.S_e_det_dyn_conn

theorem OMA.solution :
    type_of% @OMA.S_e_det_dyn_conn.main :=
  ⟨fun n σ =>
    have ⟨h, k, c⟩ := OMA.S_e_det_dyn_conn.run σ _ _ (OMA.S_e_det_dyn_conn.init n)
    ⟨k, c, fun u v => (OMA.S_e_det_dyn_conn.qs h u v).1, fun u v => (OMA.S_e_det_dyn_conn.qs h u v).2⟩,
  fun _ _ _ _ => ⟨OMA.S_e_det_dyn_conn.ins_iff, OMA.S_e_det_dyn_conn.del_iff,
    fun ⟨a, b, c, d⟩ e => d ((OMA.S_e_det_dyn_conn.del_iff e a b).2 c)⟩⟩
