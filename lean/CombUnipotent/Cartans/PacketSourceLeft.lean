import CombUnipotent.Cartans.PacketSource

/-! # Identifying the surviving part of the maximal double cell with the left cell -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit

open Module Representation Wall Finset Wreath SignedPerm OAI.Saxl

variable {P : Packet} {D : P.Rows} {E : D.RegularInput}
  {B : Out E} {M : B.Maximal} {A : Geometry M}

abbrev lives (E : D.RegularInput) (k : Vertex D) := Nontrivial (E.Y k).V

/-- Translation into the singular block. By Jantzen, projection returns
a single irreducible or zero. The unprojected series includes all central
characters. The last two facts are Joseph's theorem and the strict
associated-variety drop for a proper inclusion of primitive ideals. -/
structure Into (A : Geometry M) where
  ι : Type
  [finite : Fintype ι]
  [decide : DecidableEq ι]
  Δ : D.highest.R →ₐ[ℂ] Matrix ι ι D.highest.R
  T : Vertex D → Fibre D.highest.R
  tensor (k) : Fibre.Tensor Δ (D.highest.comparison.B k) (T k)
  Other : Type
  other : Other → Fibre D.highest.R
  factors : Vertex D → List (Vertex D ⊕ Other)
  series (k) : Series (T k) (Sum.elim E.Y other) ⊤ (factors k)
  separates (e k) : Separated (other e) (E.Y k)
  simple (k) : lives E k → (E.Y k).Simple
  jantzen (k) : project (factors k) = if lives E k then [k] else []
  no_descent (k) : lives E k → ∀ j, P.simple j ∈ Set.range P.φ →
    Nontrivial ((atRoot D j).Y k).V
  joseph (k) : lives E k → zeros A.symbol (E.Y k).ann = A.orbit (family D k)
  strict (k t) : lives E k → lives E t → (E.Y k).ann < (E.Y t).ann →
    zeros A.symbol (E.Y t).ann ⊂ zeros A.symbol (E.Y k).ann

attribute [instance] Into.finite Into.decide

abbrev leftAction (D : P.Rows) := lhs (realize D.highest.Y)

theorem block_entry (D : P.Rows) (z : D.highest.C) (i j : D.highest.K z)
    (g : D.highest.H × P.G) :
    D.highest.c.repr (realize D.highest.Y g (D.highest.c ⟨z,i⟩)) ⟨z,j⟩ =
      (D.highest.d z).repr (realize (D.highest.Q z) g (D.highest.d z i)) j :=
  (D.highest.order.rows.total D.highest.order.generates).entry g z j i

namespace Into

variable (I : Into A) (C : Cells D)

include I in
theorem down {k l : Vertex D} (hrch : reach (leftAction D) D.highest.c k l) (hl : lives E l) :
    lives E k ∧ (E.Y k).ann ≤ (E.Y l).ann := by
  have hle := (D.highest.comparison.order _ _).mpr hrch
  have ht : (I.T k).ann ≤ (I.T l).ann := by
    intro x hx
    exact ((I.tensor l).entries x).mpr fun i j ↦ hle (((I.tensor k).entries x).mp hx i j)
  have hr : l ∈ project (I.factors l) := by rw [I.jantzen,ite_eq_left hl]; simp
  have ha : (I.T l).ann ≤ (E.Y l).ann := (I.series l).lower _ (mem_project.mp hr)
  obtain ⟨u | e,hu,h⟩ := (I.series k).upper (I.simple l hl) (ht.trans ha)
  · have hp := mem_project.mpr hu
    rw [I.jantzen] at hp
    split at hp
    · next hk =>
      obtain rfl := List.mem_singleton.mp hp
      exact ⟨hk,h⟩
    · simp at hp
  · exact ((I.separates e l).exclude (I.simple l hl) h).elim

include I C in
theorem node {z : D.highest.C} {i : D.highest.K z} (hi : lives E ⟨z,i⟩)
    (j : P.J) (hj : P.simple j ∈ Set.range P.φ) : j ∉ (C.graph z).descent i := by
  intro hd
  have hg := (C.graph z).neg i j hd
  rw [C.basis] at hg
  have hu := ((atRoot D j).highFormula _ (I.no_descent _ hi j hj)).vogan.own
  change D.highest.c.repr (realize D.highest.Y (1,P.simple j)
    (D.highest.c ⟨z,i⟩)) ⟨z,i⟩ = 1 at hu
  rw [block_entry D z i i] at hu
  change (D.highest.d z).repr (block D z (P.simple j) (D.highest.d z i)) i = 1 at hu
  rw [hg] at hu
  norm_num at hu

include I C in
theorem coord {z : D.highest.C} {i : D.highest.K z} (hi : lives E ⟨z,i⟩)
    (s : P.H) (x : (D.highest.Q z).V) :
    (D.highest.d z).coord i (block D z (P.φ s) x) = (D.highest.d z).coord i x := by
  refine Cartans.OrbitTable.generators_induction E.stabilizer.simple
    (fun u ↦ ∀ v, (D.highest.d z).coord i (block D z (P.φ u) v) = (D.highest.d z).coord i v)
    ?_ ?_ ?_ s x
  · rintro t ⟨j,hj⟩ v
    rw [hj,← C.basis]
    exact (C.graph z).coord i j (I.node C hi j ⟨t,hj⟩) v
  · intro v
    rw [map_one,map_one]
    rfl
  · intro u v hu hv y
    rw [map_mul,map_mul]
    exact (hu _).trans (hv _)

include I C in
theorem coeff {z : D.highest.C} {i : D.highest.K z} (hi : lives E ⟨z,i⟩)
    (j : D.highest.K z) :
    D.highest.c.repr (reynolds (rightAction D) P.φ (D.highest.c ⟨z,j⟩)) ⟨z,i⟩ =
      if j = i then (Nat.card (⊤ : Subgroup P.H) : ℂ) else 0 := by
  let := Fintype.ofFinite (⊤ : Subgroup P.H)
  rw [entry]
  change (D.highest.d z).coord i (reynolds (block D z) P.φ (D.highest.d z j)) = _
  rw [reynolds,par_apply,map_sum]
  rw [sum_congr rfl (fun s _ ↦ I.coord C hi s.val (D.highest.d z j))]
  simp only [Basis.coord_apply,Basis.repr_self_apply,sum_const,card_univ,nsmul_eq_mul,
    Nat.card_eq_fintype_card]
  split <;> simp

include I C in
theorem self {k : Vertex D} (hk : lives E k) :
    (B.T k).ann ≤ (D.highest.comparison.B k).ann := by
  obtain ⟨z,i⟩ := k
  have hp : (⟨z,i⟩ : Vertex D) ∈ project (B.factors ⟨z,i⟩) := by
    rw [B.mem,I.coeff C hk,ite_eq_left rfl]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  exact (B.series _).lower _ (mem_project.mp hp)

include I C in
theorem up {k l : Vertex D} (he : k.1 = l.1) (hl : lives E l)
    (h : (E.Y k).ann ≤ (E.Y l).ann) : reach (leftAction D) D.highest.c k l := by
  obtain ⟨u,hu,hr⟩ := B.transfer h (I.self C hl)
  obtain ⟨ha,_⟩ := I.down hr hl
  have ht : u.1 = k.1 := by
    have r : reach (realize D.highest.Y) D.highest.c l k :=
      ((D.highest.order.rows.partition _ _).mpr he.symm).1
    have s : reach (realize D.highest.Y) D.highest.c u l := (Wall.mixed _ u l).mp (left_both hr)
    exact (D.highest.order.rows.partition _ _).mp ⟨s.trans r,B.right_step hu⟩
  have hk : u = k := by
    clear he h hr
    obtain ⟨z,i⟩ := u
    obtain ⟨w,j⟩ := k
    change z = w at ht
    subst w
    by_cases hv : j = i
    · rw [hv]
    rw [B.mem,I.coeff C ha,ite_eq_right hv] at hu
    exact (hu rfl).elim
  rw [hk] at hr
  exact hr

include I C in
/-- The missing strictness justification in Lemma 3.35. -/
theorem lemma_3_35 {k : Vertex D} (hk : lives E k) :
    (E.Y k).ann = (E.Y M.t).ann ↔ k.1 = M.t.1 := by
  constructor
  · intro hi
    have h : reach (realize D.highest.Y) D.highest.c M.t k := by
      obtain ⟨l,hl,hr⟩ := B.transfer hi.ge (I.self C hk)
      exact (B.right_step hl).trans ((Wall.mixed _ _ _).mp (left_both hr))
    exact (D.highest.order.rows.partition k M.t).mp ⟨M.reaches_top k hk,h⟩
  · intro he
    refine (M.greatest k hk).eq_or_lt.resolve_right fun hlt ↦ ?_
    apply (I.strict _ _ hk M.alive_top hlt).2
    rw [I.joseph k hk,I.joseph M.t M.alive_top,family,family,he]

include I C in
/-- The left cell of the maximal ideal consists exactly of the surviving
columns in its double cell. -/
theorem left_iff (k : Vertex D) :
    k ∈ cell (leftAction D) D.highest.c M.t ↔ k.1 = M.t.1 ∧ lives E k := by
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨(D.highest.order.rows.partition _ _).mp
      ⟨(Wall.mixed _ _ _).mp (left_both h₂),(Wall.mixed _ _ _).mp (left_both h₁)⟩,
      (I.down h₂ M.alive_top).1⟩
  · rintro ⟨he,hk⟩
    have hi := (I.lemma_3_35 C hk).mpr he
    exact ⟨I.up C he.symm hk hi.ge,I.up C he M.alive_top hi.le⟩

include I C in
/-- Lemma 3.35 in the language of the special representations. -/
theorem maximal_iff_label {k : Vertex D} (hk : lives E k) :
    (E.Y k).ann = (E.Y M.t).ann ↔ headLabel D k.1 = headLabel D M.t.1 := by
  rw [I.lemma_3_35 C hk]
  refine ⟨congrArg _,fun h ↦ C.fjmn _ _ ?_⟩
  rw [← (C.goldie k.1).lem_3_36,← (C.goldie M.t.1).lem_3_36,h]

end Into

end BMSZ.Theory.Packet.Source
