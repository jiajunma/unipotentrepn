import CombUnipotent.Unitary.Whittaker

/-! # Composition series via short exact sequences in the smooth category -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

variable {G : Type} [Group G] {U X Y : Action G}

structure ShortExact (U X Y : Action G) where
  i : U.V →L[ℂ] X.V
  q : X.V →L[ℂ] Y.V
  inc : U.Intertwines X i
  proj : X.Intertwines Y q
  closed : Topology.IsClosedEmbedding i
  openMap : IsOpenMap q
  onto : Function.Surjective q
  exactness : LinearMap.ker q.toLinearMap = LinearMap.range i.toLinearMap

theorem ShortExact.injective (E : ShortExact U X Y) (h : Subsingleton U.V) :
    Function.Injective E.q := by
  change Function.Injective E.q.toLinearMap
  rw [← ker_eq_bot,E.exactness,range_eq_bot]
  ext u
  rw [Subsingleton.elim u 0,map_zero]
  rfl

theorem ShortExact.simple (E : ShortExact U X Y) (h : Subsingleton U.V)
    (s : Y.Simple) : X.Simple := by
  have hi := E.injective h
  let := s.1
  refine ⟨E.onto.nontrivial,?_⟩
  intro P hc hp
  let W := P.map E.q.toLinearMap
  have hw : IsClosed (W : Set Y.V) := by
    change IsClosed (E.q '' (P : Set X.V))
    rw [← isOpen_compl_iff,← Set.image_compl_eq ⟨hi,E.onto⟩]
    exact E.openMap _ hc.isOpen_compl
  have hs : ∀ g v, v ∈ W → Y.act g v ∈ W := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨X.act g x,hp _ _ hx,E.proj _ _⟩
  have he : W.comap E.q.toLinearMap = P := Submodule.comap_map_eq_of_injective hi P
  rw [← he]
  rcases s.2 W hw hs with hw|hw
  · left
    rw [hw,Submodule.comap_bot,ker_eq_bot.mpr hi]
  · right
    rw [hw,Submodule.comap_top]

/-- A composition series with a prescribed predicate on its terms.
We take the quotients to be irreducible, including those at the ends. -/
inductive Series {R : Type} (P : R → Action G) (cw : Set R) : R → Prop
  | zero {x : R} (hx : Subsingleton (P x).V) : Series P cw x
  | step {u x y : R} (hu : u ∈ cw) (hx : x ∈ cw) (hy : y ∈ cw)
      (e : ShortExact (P u) (P x) (P y)) (s : (P y).Simple)
      (tail : Series P cw u) : Series P cw x

end BMSZ.Theory.UnitaryLift
