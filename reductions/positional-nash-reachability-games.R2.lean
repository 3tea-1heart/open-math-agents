import OMAStatements.S_positional_nash_reachability_games

/-!
# Peeling regions with a common return vertex

Reduction positional-nash-reachability-games.R2.
Credit: @PythonProgrammer77

A nonempty set is viable if every vertex in it has a successor in it.
On a finite graph such sets contain cycles. We eliminate settled exits
and any closed region where one vertex hits every viable set. In the
latter case the strategy works simultaneously from all starts there.
The key is to solve up to the first return and then add the wins at the
return vertex to the wins from every vertex.

In the remaining reachable arena no nonempty closed region has this
property. H1 treats intersecting cycles, H2 the case of disjoint cycles.
Both use the fixed start and a safety certificate for unrestricted
deviations as in R1 by damred. Such a certificate is equivalent to
blocking unilateral wins, by taking all vertices reachable under a
unilateral deviation.
-/

namespace OMA.R_positional_nash_reachability_games_R2
open OMA.S_positional_nash_reachability_games Function

def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (U : Set (Fin m)),
    G.start ∈ U →
    (∀ v ∈ U, ∀ w, G.E v w → w ∈ U) →
    (∀ S : Set (Fin m), G.start ∈ S → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) → U ⊆ S) →
    (∀ S : Set (Fin m), S ⊆ U → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) →
      ∀ h ∈ S, ∃ A : Set (Fin m), A ⊆ S ∧ A.Nonempty ∧ h ∉ A ∧
        ∀ v ∈ A, ∃ w ∈ A, G.E v w) →
    ¬ (∃ A B : Set (Fin m), A ⊆ U ∧ B ⊆ U ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ (∀ v ∈ A, ∃ w ∈ A, G.E v w) ∧ (∀ v ∈ B, ∃ w ∈ B, G.E v w)) →
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
        σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)

def H2 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (U : Set (Fin m)),
    G.start ∈ U →
    (∀ v ∈ U, ∀ w, G.E v w → w ∈ U) →
    (∀ S : Set (Fin m), G.start ∈ S → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) → U ⊆ S) →
    (∀ S : Set (Fin m), S ⊆ U → (∀ v ∈ S, ∀ w, G.E v w → w ∈ S) →
      ∀ h ∈ S, ∃ A : Set (Fin m), A ⊆ S ∧ A.Nonempty ∧ h ∉ A ∧
        ∀ v ∈ A, ∃ w ∈ A, G.E v w) →
    (∃ A B : Set (Fin m), A ⊆ U ∧ B ⊆ U ∧ A.Nonempty ∧ B.Nonempty ∧
      Disjoint A B ∧ (∀ v ∈ A, ∃ w ∈ A, G.E v w) ∧ (∀ v ∈ B, ∃ w ∈ B, G.E v w)) →
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C, v ∉ G.target i ∧
        σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)

theorem agree_iter {m : ℕ} {S : Set (Fin m)} {f g : Fin m → Fin m}
    (stay : ∀ x ∈ S, f x ∈ S) (eq : ∀ x ∈ S, g x = f x)
    (x : Fin m) (hx : x ∈ S) (n : ℕ) : g^[n] x = f^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, eq x hx, ih _ (stay x hx)]

/-- A positional policy winning up to a return to h, followed by renewal. -/
theorem hub {m k : ℕ} (G : Game m k) (U : Set (Fin m))
    (succ : ∀ v ∈ U, ∃ w ∈ U, G.E v w) (h : Fin m) (hh : h ∈ U)
    (hits : ∀ A : Set (Fin m), A ⊆ U → A.Nonempty →
      (∀ v ∈ A, ∃ w ∈ A, G.E v w) → h ∈ A) :
    ∃ (f : Fin m → Fin m) (W : Fin m → Fin k → Prop),
      (∀ v ∈ U, G.E v (f v) ∧ f v ∈ U) ∧
      (∀ v ∈ U, ∀ i, W v i → ∃ n : ℕ, f^[n] v ∈ G.target i) ∧
      (∀ v ∈ U, ∀ i, ¬ W v i → v ∉ G.target i ∧
        ∀ w ∈ U, G.E v w → (G.owner v ≠ i → w = f v) → ¬ W w i) := by
  classical
  let P (S : Set (Fin m)) := S ⊆ U ∧
    (∀ v ∈ S, ∀ w ∈ U, G.E v w → w ≠ h → w ∈ S) ∧
    ∃ (f : Fin m → Fin m) (W : Fin m → Fin k → Prop),
      (∀ v ∈ S, G.E v (f v) ∧ (f v ∈ S ∨ f v = h)) ∧
      (∀ v ∈ S, ∀ i, W v i → ∀ g : Fin m → Fin m,
        (∀ x ∈ S, g x = f x) → ∃ n : ℕ, g^[n] v ∈ G.target i) ∧
      (∀ v ∈ S, ∀ i, ¬ W v i → v ∉ G.target i ∧
        ∀ w ∈ U, G.E v w → (G.owner v ≠ i → w = f v) → w ≠ h → ¬ W w i)
  have empty : P ∅ := by
    refine ⟨Set.empty_subset _, by simp, id, fun _ _ => False, ?_, ?_, ?_⟩ <;> simp
  have all : ∀ S, P S → P U := by
    intro S
    induction S using WellFoundedGT.induction with
    | ind S ih =>
      rintro pS
      by_cases he : S = U
      · rwa [← he]
      obtain ⟨sub, down, f, W, legal, win, lose⟩ := pS
      obtain ⟨v, vu, vs, next⟩ : ∃ v ∈ U, v ∉ S ∧
          ∀ w ∈ U, G.E v w → w ≠ h → w ∈ S := by
        by_contra! no
        let A := (U \ S) \ {h}
        have step : ∀ x ∈ U, x ∉ S → ∃ y ∈ A, G.E x y := by
          intro x xu xs
          obtain ⟨y, yu, edge, yh, ys⟩ := no x xu xs
          exact ⟨y, ⟨⟨yu, ys⟩, yh⟩, edge⟩
        obtain ⟨x, xu, xs⟩ := Set.not_subset.mp (show ¬ U ⊆ S from fun q => he (Set.Subset.antisymm sub q))
        obtain ⟨y, ya, _⟩ := step x xu xs
        have ha := hits A (fun _ z => z.1.1) ⟨y, ya⟩ (fun a z => step a z.1.1 z.1.2)
        exact ha.2 rfl
      let winAt (x : Fin m) (i : Fin k) := x ≠ h ∧ W x i
      obtain ⟨w, wu, ew, best⟩ : ∃ w ∈ U, G.E v w ∧
          ∀ x ∈ U, G.E v x → winAt x (G.owner v) → winAt w (G.owner v) := by
        by_cases can : ∃ x ∈ U, G.E v x ∧ winAt x (G.owner v)
        · obtain ⟨x, xu, e, hx⟩ := can
          exact ⟨x, xu, e, fun _ _ _ _ => hx⟩
        obtain ⟨x, xu, e⟩ := succ v vu
        exact ⟨x, xu, e, fun y yu ey hy => (can ⟨y, yu, ey, hy⟩).elim⟩
      let g := update f v w
      let V := update W v (fun i => v ∈ G.target i ∨ winAt w i)
      have gf : ∀ x ∈ S, g x = f x :=
        fun x hx => update_of_ne (ne_of_mem_of_not_mem hx vs) _ _
      have VW : ∀ x ∈ S, V x = W x :=
        fun x hx => update_of_ne (ne_of_mem_of_not_mem hx vs) _ _
      have gv : g v = w := update_self ..
      refine ih (insert v S) (Set.ssubset_insert vs)
        ⟨Set.insert_subset vu sub, ?_, g, V, ?_, ?_, ?_⟩
      · rintro x hx y yu e yh
        apply Set.mem_insert_of_mem
        rcases hx with rfl | xs
        · exact next y yu e yh
        exact down x xs y yu e yh
      · rintro x (rfl | xs)
        · rw [gv]
          exact ⟨ew, or_iff_not_imp_right.mpr fun wh => Set.mem_insert_of_mem _ (next _ wu ew wh)⟩
        rw [gf x xs]
        exact ⟨(legal x xs).1, (legal x xs).2.imp_left (Set.mem_insert_of_mem _)⟩
      · rintro x hx i vi p eq
        have old : ∀ y ∈ S, p y = f y := fun y ys =>
          (eq y (Set.mem_insert_of_mem _ ys)).trans (gf y ys)
        rcases hx with rfl | xs
        · rw [show V x = _ from update_self ..] at vi
          rcases vi with hit | ⟨wh,wi⟩
          · exact ⟨0,hit⟩
          obtain ⟨n, hn⟩ := win w (next w wu ew wh) i wi p old
          refine ⟨n+1, ?_⟩
          rwa [iterate_succ_apply, eq x (Set.mem_insert _ _), gv]
        rw [VW x xs] at vi
        exact win x xs i vi p old
      · rintro x hx i vi
        rcases hx with rfl | xs
        · rw [show V x = _ from update_self ..] at vi
          refine ⟨fun h1 => vi (.inl h1), ?_⟩
          intro y yu ey ctl yh hy
          rw [VW y (next y yu ey yh)] at hy
          apply vi
          right
          by_cases same : G.owner x = i
          · subst i
            exact best y yu ey ⟨yh,hy⟩
          · rw [← gv, ← ctl same]
            exact ⟨yh,hy⟩
        rw [VW x xs] at vi
        obtain ⟨avoid, block⟩ := lose x xs i vi
        refine ⟨avoid, ?_⟩
        intro y yu ey ctl yh hy
        rw [gf x xs] at ctl
        rw [VW y (down x xs y yu ey yh)] at hy
        exact block y yu ey ctl yh hy
  obtain ⟨_, _, f, W, legal, win, lose⟩ := all ∅ empty
  have inside : ∀ v ∈ U, f v ∈ U := fun v hv => (legal v hv).2.elim id (fun e => e.symm ▸ hh)
  have visit : ∀ v ∈ U, ∃ n : ℕ, f^[n] v = h := by
    intro v vu
    let A := Set.range (fun n : ℕ => f^[n] v)
    have sub : A ⊆ U := by
      rintro _ ⟨n,rfl⟩
      induction n with
      | zero => exact vu
      | succ n ih => change f^[n+1] v ∈ U; rw [iterate_succ_apply']; exact inside _ ih
    have step : ∀ x ∈ A, ∃ y ∈ A, G.E x y := by
      intro x hx
      refine ⟨f x, ?_, (legal x (sub hx)).1⟩
      obtain ⟨n,rfl⟩ := hx
      exact ⟨n+1, iterate_succ_apply' ..⟩
    exact hits A sub ⟨v,0,rfl⟩ step
  refine ⟨f, fun v i => W v i ∨ W h i,
    fun v vu => ⟨(legal v vu).1, inside v vu⟩, ?_, ?_⟩
  · rintro v vu i (wv|wh)
    · exact win v vu i wv f (fun _ _ => rfl)
    obtain ⟨n,hn⟩ := visit v vu
    obtain ⟨t,ht⟩ := win h hh i wh f (fun _ _ => rfl)
    exact ⟨t+n, by rwa [iterate_add_apply, hn]⟩
  · intro v vu i no
    obtain ⟨nv,nh⟩ := not_or.mp no
    obtain ⟨a,d⟩ := lose v vu i nv
    refine ⟨a, fun w wu e p => not_or.mpr ⟨?_,nh⟩⟩
    by_cases wh : w = h
    · rwa [wh]
    exact d w wu e p wh

theorem safe_orbit {m k : ℕ} (G : Game m k) (f : Fin m → Fin m)
    (i : Fin k) (S : Fin m → Prop) (init : S G.start)
    (step : ∀ v, S v → v ∉ G.target i ∧
      ∀ w, G.E v w → (G.owner v ≠ i → w = f v) → S w) :
    ∀ ρ, IsDeviation G f i ρ → ¬ Wins G i ρ := by
  rintro ρ ⟨first, next⟩ ⟨t, hit⟩
  have inv : ∀ n, S (ρ n) := by
    intro n
    induction n with
    | zero => rwa [first]
    | succ n ih => exact (step _ ih).2 _ (next n).1 (next n).2
  exact (step _ (inv t)).1 hit

theorem main : H1 → H2 → type_of% @OMA.S_positional_nash_reachability_games.main := by
  classical
  intro intersecting disjoint m k G
  let P (S : Set (Fin m)) :=
    ∃ (f : Fin m → Fin m) (W : Fin m → Fin k → Prop),
      (∀ v, G.E v (f v)) ∧ (∀ v ∈ S, f v ∈ S) ∧
      (∀ v ∈ S, ∀ i, W v i → ∃ n : ℕ, f^[n] v ∈ G.target i) ∧
      (∀ v ∈ S, ∀ i, ¬ W v i → v ∉ G.target i ∧
        ∀ w, G.E v w → (G.owner v ≠ i → w = f v) → w ∈ S ∧ ¬ W w i)
  have init : P ∅ := by
    choose f ef using G.hasSucc
    exact ⟨f, fun _ _ => False, ef, by simp, by simp, by simp⟩
  suffices ∀ S, P S → ∃ σ, IsPositionalNash G σ from this _ init
  intro S
  induction S using WellFoundedGT.induction with
  | ind S ih =>
    rintro ⟨f, W, legal, stay, win, lose⟩
    by_cases hit : G.start ∈ S
    · refine ⟨f, legal, ?_⟩
      intro i hi
      have h : ¬ W G.start i := fun y => hi (win _ hit i y)
      exact safe_orbit G f i (fun v => v ∈ S ∧ ¬ W v i) ⟨hit,h⟩
        (fun v p => lose v p.1 i p.2)
    -- A vertex can be settled if it has a favourable settled exit or all exits are settled.
    by_cases peel : ∃ v ∉ S, ∃ w ∈ S, G.E v w ∧
        (W w (G.owner v) ∨ ∀ x, G.E v x → x ∈ S)
    · obtain ⟨v,vs,w,ws,vw,rule⟩ := peel
      obtain ⟨y,ys,vy,best⟩ : ∃ y ∈ S, G.E v y ∧
          (W y (G.owner v) ∨ ∀ x, G.E v x → x ∈ S ∧ ¬ W x (G.owner v)) := by
        by_cases good : ∃ x ∈ S, G.E v x ∧ W x (G.owner v)
        · obtain ⟨x,xs,ex,hx⟩ := good
          exact ⟨x,xs,ex,.inl hx⟩
        have all := rule.resolve_left (fun wi => good ⟨w,ws,vw,wi⟩)
        exact ⟨w,ws,vw,.inr fun x ex => ⟨all x ex,fun wx => good ⟨x,all x ex,ex,wx⟩⟩⟩
      let g := update f v y
      let V := update W v (fun i => v ∈ G.target i ∨ W y i)
      have gf : ∀ x ∈ S, g x = f x :=
        fun x hx => update_of_ne (ne_of_mem_of_not_mem hx vs) _ _
      have VW : ∀ x ∈ S, V x = W x :=
        fun x hx => update_of_ne (ne_of_mem_of_not_mem hx vs) _ _
      have gv : g v = y := update_self ..
      refine ih (insert v S) (Set.ssubset_insert vs) ⟨g,V,?_,?_,?_,?_⟩
      · intro x
        by_cases xv : x = v
        · rwa [xv, gv]
        rw [show g x = f x from update_of_ne xv _ _]
        exact legal x
      · rintro x (rfl | xs)
        · exact Set.mem_insert_of_mem _ (gv.symm ▸ ys : g x ∈ S)
        rw [gf x xs]
        exact Set.mem_insert_of_mem _ (stay x xs)
      · rintro x hx i vi
        rcases hx with rfl | xs
        · rw [show V x = _ from update_self ..] at vi
          rcases vi with h | h
          · exact ⟨0,h⟩
          obtain ⟨n,hn⟩ := win y ys i h
          exact ⟨n+1, by rwa [iterate_succ_apply, gv, agree_iter stay gf y ys]⟩
        rw [VW x xs] at vi
        obtain ⟨n,hn⟩ := win x xs i vi
        exact ⟨n, by rwa [agree_iter stay gf x xs]⟩
      · rintro x hx i vi
        rcases hx with rfl | xs
        · rw [show V x = _ from update_self ..] at vi
          refine ⟨fun h => vi (.inl h), ?_⟩
          intro z ez ctl
          obtain ⟨zs, nz⟩ : z ∈ S ∧ ¬ W z i := by
            by_cases who : G.owner x = i
            · subst i
              exact best.resolve_left (fun h => vi (.inr h)) z ez
            rw [ctl who, gv]
            exact ⟨ys,fun h => vi (.inr h)⟩
          rw [VW z zs]
          exact ⟨Set.mem_insert_of_mem _ zs,nz⟩
        rw [VW x xs] at vi
        obtain ⟨av,block⟩ := lose x xs i vi
        refine ⟨av,?_⟩
        intro z ez ctl
        rw [gf x xs] at ctl
        obtain ⟨zs,nz⟩ := block z ez ctl
        rw [VW z zs]
        exact ⟨Set.mem_insert_of_mem _ zs,nz⟩
    push Not at peel
    have live : ∀ v ∉ S, ∃ w, G.E v w ∧ w ∉ S := by
      intro v vs
      by_contra! all
      obtain ⟨w,e⟩ := G.hasSucc v
      exact (peel v vs w (all w e) e).2.elim fun x hx => hx.2 (all x hx.1)
    have exit : ∀ v ∉ S, ∀ w ∈ S, G.E v w → ¬ W w (G.owner v) :=
      fun v vs w ws e => (peel v vs w ws e).1
    let H : Game m k := {
      G with
      E := fun x y => G.E x y ∧ (x ∉ S → y ∉ S)
      hasSucc := by
        intro x
        by_cases xs : x ∈ S
        · exact ⟨f x,legal x,fun h => (h xs).elim⟩
        obtain ⟨y,e,ys⟩ := live x xs
        exact ⟨y,e,fun _ => ys⟩ }
    let U : Set (Fin m) := {x | ∀ T : Set (Fin m), H.start ∈ T →
      (∀ a ∈ T, ∀ b, H.E a b → b ∈ T) → x ∈ T}
    have root : H.start ∈ U := fun _ e _ => e
    have closed : ∀ v ∈ U, ∀ w, H.E v w → w ∈ U :=
      fun v hv w e T t cl => cl v (hv T t cl) w e
    have minimal : ∀ T : Set (Fin m), H.start ∈ T →
        (∀ a ∈ T, ∀ b, H.E a b → b ∈ T) → U ⊆ T :=
      fun T t cl _ hu => hu T t cl
    have outside : ∀ x ∈ U, x ∉ S :=
      fun x xu => minimal Sᶜ hit (fun _ h _ e => e.2 h) xu
    by_cases hard : ∀ T : Set (Fin m), T ⊆ U → (∀ v ∈ T, ∀ w, H.E v w → w ∈ T) →
        ∀ h ∈ T, ∃ A : Set (Fin m), A ⊆ T ∧ A.Nonempty ∧ h ∉ A ∧
          ∀ v ∈ A, ∃ w ∈ A, H.E v w
    · -- Solve on the reachable remainder, then splice in the settled policy.
      obtain ⟨g,gl,cert⟩ := Classical.byCases (p := ∃ A B : Set (Fin m),
          A ⊆ U ∧ B ⊆ U ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
          (∀ v ∈ A, ∃ w ∈ A, H.E v w) ∧ (∀ v ∈ B, ∃ w ∈ B, H.E v w))
        (disjoint m k H U root closed minimal hard)
        (intersecting m k H U root closed minimal hard)
      let p := fun v => if v ∈ S then f v else g v
      have pf : ∀ v ∈ S, p v = f v := fun _ hv => if_pos hv
      have pg : ∀ v ∉ S, p v = g v := fun _ hv => if_neg hv
      refine ⟨p, ?_, ?_⟩
      · intro v
        by_cases vs : v ∈ S
        · rw [pf v vs]; exact legal v
        rw [pg v vs]; exact (gl v).1
      intro i loss
      rcases cert i with ⟨n, hn⟩ | ⟨C, cs, safe⟩
      · exfalso
        apply loss
        refine ⟨n,?_⟩
        change p^[n] H.start ∈ H.target i
        rw [agree_iter (fun v vu => closed v vu _ (gl v)) (fun v vu => pg v (outside v vu))
          H.start root]
        exact hn
      refine safe_orbit G p i (fun v => (v ∈ S ∧ ¬ W v i) ∨ (v ∉ S ∧ v ∈ C))
        (.inr ⟨hit,cs⟩) ?_
      rintro v (⟨vs,nv⟩|⟨vs,vc⟩)
      · obtain ⟨av,d⟩ := lose v vs i nv
        refine ⟨av,?_⟩
        intro w e ctl
        rw [pf v vs] at ctl
        exact .inl (d w e ctl)
      obtain ⟨av,nc,dc⟩ := safe v vc
      refine ⟨av,?_⟩
      intro w e ctl
      rw [pg v vs] at ctl
      by_cases vi : G.owner v = i
      · by_cases ws : w ∈ S
        · exact .inl ⟨ws,vi ▸ exit v vs w ws e⟩
        exact .inr ⟨ws,dc vi w ⟨e,fun _ => ws⟩⟩
      rw [ctl vi]
      exact .inr ⟨(gl v).2 vs,nc⟩
    push Not at hard
    obtain ⟨T, tu, tclosed, h, ht, no⟩ := hard
    have ts : ∀ x ∈ T, x ∉ S := fun x xt => outside x (tu xt)
    have internal : ∀ x ∈ T, ∀ y, G.E x y → y ∉ S → y ∈ T :=
      fun x xt y e ys => tclosed x xt y ⟨e,fun _ => ys⟩
    have succ : ∀ x ∈ T, ∃ y ∈ T, G.E x y := by
      intro x xt
      obtain ⟨y,e,ys⟩ := live x (ts x xt)
      exact ⟨y,internal x xt y e ys,e⟩
    have hits : ∀ A : Set (Fin m), A ⊆ T → A.Nonempty →
        (∀ v ∈ A, ∃ w ∈ A, G.E v w) → h ∈ A := by
      intro A at' ne go
      by_contra hh
      obtain ⟨v,va,stuck⟩ := no A at' ne hh
      obtain ⟨w,wa,e⟩ := go v va
      exact stuck w wa ⟨e,fun _ => ts w (at' wa)⟩
    obtain ⟨g,V,gl,gw,gb⟩ := hub G T succ h ht hits
    let p := fun v => if v ∈ T then g v else f v
    let Z := fun v => if v ∈ T then V v else W v
    have pf : ∀ x ∈ S, p x = f x := fun x xs => if_neg (fun xt => ts x xt xs)
    have pg : ∀ x ∈ T, p x = g x := fun _ xt => if_pos xt
    have zw : ∀ x ∈ S, Z x = W x := fun x xs => if_neg (fun xt => ts x xt xs)
    have zv : ∀ x ∈ T, Z x = V x := fun _ xt => if_pos xt
    have bigger : S ⊂ S ∪ T :=
      ⟨Set.subset_union_left, fun sub => ts h ht (sub (.inr ht))⟩
    refine ih _ bigger ⟨p,Z,?_,?_,?_,?_⟩
    · intro x
      by_cases xt : x ∈ T
      · rw [pg x xt]; exact (gl x xt).1
      rw [show p x = f x from if_neg xt]; exact legal x
    · rintro x (xs|xt)
      · rw [pf x xs]; exact .inl (stay x xs)
      rw [pg x xt]; exact .inr (gl x xt).2
    · rintro x (xs|xt) i zx
      · rw [zw x xs] at zx
        obtain ⟨n,hn⟩ := win x xs i zx
        exact ⟨n, by rwa [agree_iter stay pf x xs]⟩
      rw [zv x xt] at zx
      obtain ⟨n,hn⟩ := gw x xt i zx
      exact ⟨n, by rwa [agree_iter (fun v vt => (gl v vt).2) pg x xt]⟩
    · rintro x (xs|xt) i zx
      · rw [zw x xs] at zx
        obtain ⟨av,ds⟩ := lose x xs i zx
        refine ⟨av,?_⟩
        intro y e ctl
        rw [pf x xs] at ctl
        obtain ⟨ys,wy⟩ := ds y e ctl
        rw [zw y ys]
        exact ⟨.inl ys,wy⟩
      rw [zv x xt] at zx
      obtain ⟨av,dt⟩ := gb x xt i zx
      refine ⟨av,?_⟩
      intro y e ctl
      rw [pg x xt] at ctl
      by_cases ys : y ∈ S
      · have who : G.owner x = i := by
          by_contra ne
          rw [ctl ne] at ys
          exact ts _ (gl x xt).2 ys
        rw [zw y ys, ← who]
        exact ⟨.inl ys,exit x (ts x xt) y ys e⟩
      have yt := internal x xt y e ys
      rw [zv y yt]
      exact ⟨.inr yt,dt y yt e ctl⟩

end OMA.R_positional_nash_reachability_games_R2
