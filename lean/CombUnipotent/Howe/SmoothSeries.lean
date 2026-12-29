import CombUnipotent.Howe.SmoothSubmodule

/-!
# A composition series in the category of actual smooth actions

Pass to a maximal proper submodule and use the closed embedding
into the original space to measure the decrease. The induction uses
the descending chain condition on that one space.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images
open Theory.GoodCoinvariant (Length)
open Theory.UnitaryLift (ShortExact)

variable {G : Type} [Group G] {U X Y Z : Action G} (f : Y.V →L[ℂ] X.V)

theorem range_invariant (e : Y.Intertwines X f) (k : Topology.IsClosedEmbedding f) :
    IsClosed (f.toLinearMap.range : Set X.V) ∧
      ∀ g x, x ∈ f.toLinearMap.range → operators X g x ∈ f.toLinearMap.range := by
  refine ⟨k.isClosed_range,?_⟩
  rintro g _ ⟨y,rfl⟩
  exact ⟨_,e g y⟩

theorem strict_step (hf : Function.Injective f) (a : ShortExact U Y Z) (s : Z.Simple) :
    (f.comp a.i).toLinearMap.range < f.toLinearMap.range := by
  refine lt_of_le_not_ge (fun _ ⟨x,hx⟩ ↦ ⟨a.i x,hx⟩) (fun h ↦ ?_)
  have := s.1
  obtain ⟨z,hz⟩ := exists_ne (0 : Z.V)
  obtain ⟨y,rfl⟩ := a.onto z
  obtain ⟨x,hx⟩ := h (show f y ∈ f.toLinearMap.range from ⟨y,rfl⟩)
  apply hz
  change y ∈ a.q.toLinearMap.ker
  rw [a.exactness]
  exact ⟨x,hf hx⟩

variable {S : ClassicalGroup} {d : S.CoverData}

theorem simple_step {Y : Action S.G} (a : CasselmanWallach d (operators Y)) [Nontrivial Y.V] :
    ∃ U Z : Action S.G, CasselmanWallach d (operators U) ∧
      CasselmanWallach d (operators Z) ∧ Nonempty (ShortExact U Y Z) ∧ Z.Simple := by
  obtain ⟨N,hN⟩ := maximal_exists a.chains.1
  let t := exact_cut (A := Y) N.prop.1 N.prop.2
  exact ⟨_,_,smooth_sub N a,smooth_quotient (d := d) a ⟨_,t.proj,t.onto,t.openMap⟩,
    ⟨t⟩,simple_quotient N.prop.1 N.prop.2 (proper_max N hN)⟩

theorem length {X : Action S.G} (a : CasselmanWallach d (operators X)) :
    Length (smoothCategory d) X := by
  let L (N : Invariant (operators X)) := ∀ (Y : Action S.G),
    CasselmanWallach d (operators Y) → ∀ f : Y.V →L[ℂ] X.V, Y.Intertwines X f →
      Topology.IsClosedEmbedding f → f.toLinearMap.range = N.val → Length (smoothCategory d) Y
  have h : ∀ N, L N := by
    intro N
    refine a.chains.2.induction N ?_
    intro M ih Y b f e k r
    rcases subsingleton_or_nontrivial Y.V with h|h
    · exact .zero h
    obtain ⟨U,Z,u,z,⟨t⟩,hs⟩ := simple_step b
    have c := k.comp t.closed
    have v : U.Intertwines X (f.comp t.i) :=
      fun g x ↦ (congrArg f (t.inc g x)).trans (e g (t.i x))
    let K : Invariant (operators X) := ⟨_,range_invariant _ v c⟩
    have hK : K < M := (show K.val < M.val from (strict_step f k.injective t hs).trans_eq r)
    exact .step u b z t hs (ih K hK U u _ v c rfl)
  exact h (whole _) X a (ContinuousLinearMap.id ℂ _) (fun _ _ ↦ rfl)
    Topology.IsClosedEmbedding.id (LinearMap.range_id)

theorem finite (d : S.CoverData) : (smoothCategory d).FiniteLength :=
  fun _ a ↦ length a

end BMSZ.Howe.SmoothTower
