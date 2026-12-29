import CombUnipotent.Howe.SmoothFormula

/-!
# The quotient map at a row of (3.16)

The map to the actual representative is an open surjection. The
identity of its kernel with the closed subspace of differences is
on the completed projective tensor product. Both actions on the
source of this map are given explicitly.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
variable (P : Choices) {xs : DualPart} {x : ℕ}
variable (p : Paint (x :: xs)) (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  {X : Action (SourceGroup p).G} [PolynormableSpace ℂ X.V]
  (a : CasselmanWallach (cover p.kind.dual p.tail.sign) (operators X))
  (e : row P p.tail = tag p.kind.dual p.tail.sign (label X))
open Analysis (CompletedTensor pureTensor Model)
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

def rowProjection :
    CompletedTensor X.V (Model Q.dim) →L[ℂ] (row_rep P p).V :=
  (comparison P p Q a e).f.comp (differences Q.ω (inputAction p X)).mkQL

theorem row_projection :
    Analysis.StarExact.Stage
      (fun h ↦ CompletedTensor.map (inputAction p X h) (Analysis.Symplectic.source Q.ω h))
      (fun g ↦ (post p).val g • (target Q.ω).onTensor X.V g)
      (rowProjection P p Q a e) (operators (row_rep P p)) := by
  let N := differences Q.ω (inputAction p X)
  let m := comparison P p Q a e
  refine ⟨m.onto.comp N.mkQ_surjective,(equivalence m).isOpenMap.comp N.isOpenMap_mkQ,?_,?_⟩
  · apply Submodule.ext
    intro u
    change m.f (N.mkQ u) = 0 ↔ u ∈ N
    exact Iff.trans (map_eq_zero_iff _ m.top.injective) (Submodule.Quotient.mk_eq_zero N)
  intro g u
  change m.f (N.mkQ ((post p).val g • (target Q.ω).onTensor X.V g u)) = _
  rw [map_smul]
  exact m.intertwines g (N.mkQ u)

theorem row_invariant (h : (SourceGroup p).G) (u : CompletedTensor X.V (Model Q.dim)) :
    rowProjection P p Q a e
      (CompletedTensor.map (inputAction p X h) (Analysis.Symplectic.source Q.ω h) u) =
    rowProjection P p Q a e u := by
  rw [← sub_eq_zero,← map_sub]
  apply (LinearMap.mem_ker (f := (rowProjection P p Q a e).toLinearMap)).mp
  rw [(row_projection P p Q a e).ker]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h,u,rfl⟩)

theorem row_equivariant (g : (TargetGroup p).G) (u : CompletedTensor X.V (Model Q.dim)) :
    (row_rep P p).act g (rowProjection P p Q a e u) =
      (post p).val g • rowProjection P p Q a e ((target Q.ω).onTensor X.V g u) := by
  rw [← map_smul]
  exact ((row_projection P p Q a e).intertwines g u).symm

include a e in
theorem row_nonzero :
    Nontrivial (row_rep P p).V ↔ Nontrivial (LiftSpace Q.ω (inputAction p X)) := by
  let i := equivalence (comparison P p Q a e)
  change Nontrivial (row_rep P p).V ↔ Nontrivial (calculation p Q X).V
  exact ⟨fun _ ↦ i.surjective.nontrivial,fun _ ↦ i.injective.nontrivial⟩

theorem row_pure_test :
    Nontrivial (row_rep P p).V ↔
      ∃ x u, rowProjection P p Q a e (pureTensor x u) ≠ 0 := by
  refine ⟨fun h ↦ ?_,fun ⟨_,_,hn⟩ ↦ ⟨_,_,hn⟩⟩
  by_contra! hz
  have he : rowProjection P p Q a e = 0 :=
    CompletedTensor.ext _ _ hz
  obtain ⟨v,hv⟩ := exists_ne (0 : (row_rep P p).V)
  obtain ⟨z,rfl⟩ := (row_projection P p Q a e).onto v
  exact hv (DFunLike.congr_fun he z)

end BMSZ.Howe.SmoothTower
