import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
A longest path of at most four edges is very restrictive. A vertex
outside it cannot touch an endpoint or two consecutive vertices. A
two-edge extension can only attach at the middle, and a three-edge
extension cannot attach at all. Consequently each longest path meets
the middle edge of every four-vertex path. Apply this to the two
middle edges of a five-vertex longest path.
-/

open SimpleGraph
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

namespace ShortPaths

variable {V : Type} {G : SimpleGraph V} {p : List V}

private structure Maximal (G : SimpleGraph V) (p : List V) : Prop where
  nd : p.Nodup
  chain : p.IsChain G.Adj
  short : p.length ≤ 5
  bound : ∀ l : List V, l.Nodup → l.IsChain G.Adj → l.length ≤ p.length

private theorem ofLongest {u v : V} {q : G.Walk u v}
    (h : IsLongestPath q) (l : q.length ≤ 4) : Maximal G q.support := by
  refine ⟨h.1.support_nodup, q.isChain_adj_support, by rw [q.length_support]; omega, ?_⟩
  intro s nd ch
  by_cases hn : s = []
  · simp [hn]
  have hb := h.2 _ _ (Walk.ofSupport s hn ch) (by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact nd)
  have ht := (Walk.ofSupport s hn ch).length_support
  rw [Walk.support_ofSupport] at ht
  rw [q.length_support]
  omega

private theorem Maximal.forbid (h : Maximal G p)
    (s : List V) (gt : p.length < s.length) (nd : s.Nodup) (ch : s.IsChain G.Adj) :
    False := (h.bound s nd ch).not_gt gt

private def Contact (G : SimpleGraph V) (p : List V) (x : V) : Prop :=
  (∀ u ∈ p, ∀ v ∈ p, G.Adj x u → G.Adj x v → u ≠ v →
    p.length = 5 ∧ ∀ w ∈ p, G.Adj x w → w = u ∨ w = v) ∧
  (∀ y, y ∉ p → G.Adj x y → ∀ u ∈ p, G.Adj x u →
    p.length = 5 ∧ p[2]? = some u ∧ ∀ z, z ∉ p → G.Adj y z → z = x) ∧
  (∀ u ∈ p, G.Adj x u → 3 ≤ p.length)

private theorem contact1 {a x : V} (h : Maximal G [a])
    (hx : x ∉ [a]) : Contact G [a] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    grind
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact2 {a b x : V} (h : Maximal G [a, b])
    (hx : x ∉ [a, b]) : Contact G [a, b] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a, b] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have nob : ¬G.Adj x b := by
    intro had
    apply h.forbid [a, b, x] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    grind
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact3 {a b c x : V} (h : Maximal G [a, b, c])
    (hx : x ∉ [a, b, c]) : Contact G [a, b, c] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a, b, c] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have noc : ¬G.Adj x c := by
    intro had
    apply h.forbid [a, b, c, x] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    have yx := hxy.ne
    have outb : ¬G.Adj x b := by
      intro had
      apply h.forbid [y, x, b, c] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    grind
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact4 {a b c d x : V} (h : Maximal G [a, b, c, d])
    (hx : x ∉ [a, b, c, d]) : Contact G [a, b, c, d] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a, b, c, d] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have nod : ¬G.Adj x d := by
    intro had
    apply h.forbid [a, b, c, d, x] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have skipb : ¬(G.Adj x b ∧ G.Adj x c) := by
    intro had
    apply h.forbid [a, b, x, c, d] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    have yx := hxy.ne
    have outb : ¬G.Adj x b := by
      intro had
      apply h.forbid [y, x, b, c, d] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    have outc : ¬G.Adj x c := by
      intro had
      apply h.forbid [a, b, c, x, y] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    grind
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact5 {a b c d e x : V} (h : Maximal G [a, b, c, d, e])
    (hx : x ∉ [a, b, c, d, e]) : Contact G [a, b, c, d, e] x := by
  have nd := h.nd
  have ch := h.chain
  simp at hx nd ch
  have noa : ¬G.Adj x a := by
    intro had
    apply h.forbid [x, a, b, c, d, e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have noe : ¬G.Adj x e := by
    intro had
    apply h.forbid [a, b, c, d, e, x] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have skipb : ¬(G.Adj x b ∧ G.Adj x c) := by
    intro had
    apply h.forbid [a, b, x, c, d, e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  have skipc : ¬(G.Adj x c ∧ G.Adj x d) := by
    intro had
    apply h.forbid [a, b, c, x, d, e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind
  · intro y hy hxy u hu hxu
    simp at hy hu
    have yx := hxy.ne
    have outb : ¬G.Adj x b := by
      intro had
      apply h.forbid [y, x, b, c, d, e] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    have outd : ¬G.Adj x d := by
      intro had
      apply h.forbid [a, b, c, d, x, y] (by simp)
      · simp; grind
      · simp; grind [SimpleGraph.adj_comm]
    have eq : u = c := by grind
    refine ⟨by simp, by simp [eq], ?_⟩
    intro z hz hyz
    by_contra hzx
    have zy := hyz.ne
    simp at hz
    apply h.forbid [z, y, x, c, d, e] (by simp)
    · simp; grind
    · simp; grind [SimpleGraph.adj_comm]
  · simp only [List.mem_cons, List.not_mem_nil, List.length_cons, List.length_nil]
    grind

private theorem contact (h : Maximal G p) {x : V} (hx : x ∉ p) : Contact G p x := by
  have le := h.short
  match p with
  | [] => simp [Contact]
  | [_] => exact contact1 h hx
  | [_,_] => exact contact2 h hx
  | [_,_,_] => exact contact3 h hx
  | [_,_,_,_] => exact contact4 h hx
  | [_,_,_,_,_] => exact contact5 h hx
  | _::_::_::_::_::_::_ => simp at le; omega

private def Near (G : SimpleGraph V) (p : List V) (x : V) : Prop :=
  ∃ u ∈ p, G.Adj x u

private theorem access (h : Maximal G p) (conn : G.Connected) (ne : p ≠ []) (x : V) :
    x ∈ p ∨ Near G p x ∨ ∃ y ∉ p, Near G p y ∧ G.Adj x y := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil p ne
  obtain ⟨walk⟩ := conn x t
  induction walk with
  | nil => exact .inl ht
  | @cons x y _ e _ ih =>
    by_cases hx : x ∈ p
    · exact .inl hx
    right
    rcases ih ht with hy | hy | ⟨w,hw,⟨u,hu,hwu⟩,hyw⟩
    · exact .inl ⟨y,hy,e⟩
    · by_cases hm : y ∈ p
      · exact .inl ⟨y,hm,e⟩
      exact .inr ⟨y,hm,hy,e⟩
    · by_cases hm : y ∈ p
      · exact .inl ⟨y,hm,e⟩
      have eq := ((contact h hw).2.1 y hm hyw.symm u hu hwu).2.2 x hx e.symm
      exact .inl ⟨u,hu,eq.symm ▸ hwu⟩

private theorem attached (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    {x y : V} (hx : x ∉ p) (hy : y ∉ p) (e : G.Adj x y) :
    Near G p x ∨ Near G p y := by
  rcases access h conn ne x with hm | hn | ⟨w,hw,⟨u,hu,hwu⟩,hxw⟩
  · contradiction
  · exact .inl hn
  · have eq := ((contact h hw).2.1 x hx hxw.symm u hu hwu).2.2 y hy e
    exact .inr ⟨u,hu,eq.symm ▸ hwu⟩

private theorem nextTo (h : Maximal G p)
    {x y u z : V} (hx : x ∉ p) (hy : y ∉ p) (e : G.Adj x y)
    (hu : u ∈ p) (hxu : G.Adj x u) (hyz : G.Adj y z) (hz : z ≠ x) :
    z = u := by
  obtain ⟨_,mid,tail⟩ := (contact h hx).2.1 y hy e u hu hxu
  have hm : z ∈ p := by by_contra hn; exact hz (tail z hn hyz)
  have eq := ((contact h hy).2.1 x hx e.symm z hm hyz).2.1
  exact Option.some.inj (eq.symm.trans mid)

-- Every longest path meets the middle edge of a four-vertex path.
private theorem cover (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d)
    (ac : a ≠ c) (bd : b ≠ d) (ad : a ≠ d) : b ∈ p ∨ c ∈ p := by
  by_contra! hmiss
  obtain ⟨hb,hc⟩ := hmiss
  apply ad
  rcases attached h conn ne hb hc bc with ⟨u,hu,e⟩ | ⟨u,hu,e⟩
  · have eq := nextTo h hb hc bc hu e cd bd.symm
    subst u
    exact nextTo h hc hb bc.symm hu cd ab.symm ac
  · have eq := nextTo h hc hb bc.symm hu e ab.symm ac
    subst u
    exact (nextTo h hb hc bc hu ab.symm cd bd.symm).symm

private theorem shortTouch (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    (lt : p.length < 5) {x y : V} (hx : x ∉ p) (e : G.Adj x y) : y ∈ p := by
  by_contra hy
  rcases attached h conn ne hx hy e with ⟨u,hu,ex⟩ | ⟨u,hu,ey⟩
  · exact lt.ne ((contact h hx).2.1 y hy e u hu ex).1
  · exact lt.ne ((contact h hy).2.1 x hx e.symm u hu ey).1

private theorem shortCenter (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    (lt : p.length < 5) {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ac : a ≠ c) :
    b ∈ p := by
  by_contra hb
  have ha := shortTouch h conn ne lt hb ab.symm
  have hc := shortTouch h conn ne lt hb bc
  exact lt.ne ((contact h hb).1 a ha c hc ab.symm bc ac).1

private theorem tiny (h : Maximal G p) (conn : G.Connected) (ne : p ≠ [])
    (lt : p.length < 3) (x : V) : x ∈ p := by
  by_contra hx
  have no : ∀ y, ¬G.Adj x y := by
    intro y e
    exact lt.not_ge ((contact h hx).2.2 y (shortTouch h conn ne (by omega) hx e) e)
  rcases access h conn ne x with hm | ⟨y,_,e⟩ | ⟨y,_,_,e⟩
  · contradiction
  · exact no y e
  · exact no y e

private theorem neighbour {x : V} (ch : p.IsChain G.Adj) (hx : x ∈ p)
    (len : 2 ≤ p.length) : Near G p x := by
  induction p with
  | nil => contradiction
  | cons a l ih =>
    obtain _ | ⟨b,t⟩ := l
    · simp at len
    have ab := ch.rel
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨b,by simp,ab⟩
    rcases List.mem_cons.mp hm with rfl | ht
    · exact ⟨a,by simp,ab.symm⟩
    have ht' := List.length_pos_of_mem ht
    obtain ⟨y, hy, e⟩ := ih ch.of_cons hm (by simp; omega)
    exact ⟨y, List.mem_cons_of_mem a hy, e⟩

private theorem fiveCase {a b c d e : V} {q r : List V} (conn : G.Connected)
    (hp : Maximal G [a,b,c,d,e]) (hq : Maximal G q) (hr : Maximal G r)
    (lq : q.length = 5) (lr : r.length = 5) (hc : c ∉ q) :
    ∃ x ∈ [a,b,c,d,e], x ∈ q ∧ x ∈ r := by
  have nq : q ≠ [] := by rintro rfl; simp at lq
  have nr : r ≠ [] := by rintro rfl; simp at lr
  have nd := hp.nd
  have ch := hp.chain
  simp at nd ch
  obtain ⟨ab,bc,cd,de⟩ := ch
  have hb := (cover hq conn nq ab bc cd (by grind) (by grind) (by grind)).resolve_right hc
  have hd := (cover hq conn nq bc cd de (by grind) (by grind) (by grind)).resolve_left hc
  have bd : b ≠ d := by grind
  have only (z : V) (hz : G.Adj c z) : z = b ∨ z = d := by
    by_cases h : z ∈ q
    · exact ((contact hq hc).1 b hb d hd bc.symm cd bd).2 z h hz
    have mid := (contact hq hc).2.1 z h hz
    exact (bd (Option.some.inj ((mid b hb bc.symm).2.1.symm.trans (mid d hd cd).2.1))).elim
  have alt : b ∈ r ∨ d ∈ r := by
    rcases cover hr conn nr ab bc cd (by grind) (by grind) (by grind) with h | h
    · exact .inl h
    obtain ⟨z,hz,ez⟩ := neighbour hr.chain h (by omega)
    rcases only z ez with rfl | rfl
    · exact .inl hz
    · exact .inr hz
  rcases alt with h | h
  · exact ⟨b,by simp,hb,h⟩
  · exact ⟨d,by simp,hd,h⟩

private theorem common {q r : List V} (conn : G.Connected)
    (hp : Maximal G p) (hq : Maximal G q) (hr : Maximal G r)
    (ne : p ≠ []) (lq : q.length = p.length) (lr : r.length = p.length) :
    ∃ x ∈ p, x ∈ q ∧ x ∈ r := by
  have nq : q ≠ [] := by rintro rfl; have := List.length_pos_iff.mpr ne; simp at *; omega
  have nr : r ≠ [] := by rintro rfl; have := List.length_pos_iff.mpr ne; simp at *; omega
  have le := hp.short
  have nd := hp.nd
  have ch := hp.chain
  match p with
  | [] => contradiction
  | [a] | [a,_] =>
    simp at lq lr
    exact ⟨a, by simp, tiny hq conn nq (by omega) a, tiny hr conn nr (by omega) a⟩
  | [a,b,c] | [a,b,c,_] =>
    simp at lq lr nd ch
    have ab : G.Adj a b := by grind
    have bc : G.Adj b c := by grind
    have ac : a ≠ c := by grind
    exact ⟨b, by simp, shortCenter hq conn nq (by omega) ab bc ac,
      shortCenter hr conn nr (by omega) ab bc ac⟩
  | [a,b,c,d,e] =>
    by_cases hc : c ∈ q
    · by_cases hc' : c ∈ r
      · exact ⟨c,by simp,hc,hc'⟩
      obtain ⟨x,hx,hxr,hxq⟩ := fiveCase conn hp hr hq lr lq hc'
      exact ⟨x,hx,hxq,hxr⟩
    · exact fiveCase conn hp hq hr lq lr hc
  | _::_::_::_::_::_::_ => simp at le; omega

end ShortPaths

theorem OMA.solution : OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R4_H1_R1.H1 := by
  intro V _ G hn conn _ _ _ _ _ _ p q r hp hq hr hs
  have eq : q.length = p.length := le_antisymm (hp.2 _ _ q hq.1) (hq.2 _ _ p hp.1)
  have er : r.length = p.length := le_antisymm (hp.2 _ _ r hr.1) (hr.2 _ _ p hp.1)
  apply ShortPaths.common conn (ShortPaths.ofLongest hp (by omega))
    (ShortPaths.ofLongest hq (by omega)) (ShortPaths.ofLongest hr (by omega))
  · exact p.support_ne_nil
  · simp [eq]
  · simp [er]
