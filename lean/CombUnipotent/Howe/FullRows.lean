import CombUnipotent.Howe.FullTwist

/-!
# Right exactness after the two characters

The same maps and kernels apply before and after the unitary twists.
At a compact predecessor, injections also remain injective.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


variable {xs : DualPart} {x : ℕ} (p : Paint (x :: xs))
  (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
  {X Y Z : Action (SourceGroup p).G}
  [PolynormableSpace ℂ X.V] [PolynormableSpace ℂ Y.V] [PolynormableSpace ℂ Z.V]
  {f : X.V →L[ℂ] Y.V} {q : Y.V →L[ℂ] Z.V}
  (hf : X.Intertwines Y f) (hq : Y.Intertwines Z q)
  (a : CasselmanWallach Q.source (operators X))
  (b : CasselmanWallach Q.source (operators Y))
  (c : CasselmanWallach Q.source (operators Z))

include a b c in
theorem calculation_right_exact (he : Function.Exact f q) (hs : Function.Surjective q) :
    IsClosed (Set.range (calculationMap p Q f hf)) ∧
    Function.Exact (calculationMap p Q f hf) (calculationMap p Q q hq) ∧
    IsOpenMap (calculationMap p Q q hq) ∧ Function.Surjective (calculationMap p Q q hq) := by
  obtain ⟨h,hk,t⟩ := Q.fullMap_right_exact f (intertwines_before p f hf) q
    (intertwines_before p q hq) (a.twist (pre p)) (b.twist (pre p)) (c.twist (pre p))
    hs (Submodule.ext he)
  exact ⟨h,fun y ↦ SetLike.ext_iff.mp hk y,t⟩

include a b in
theorem calculation_injective [CompactSpace (SourceGroup p).G] (h : Function.Injective f) :
    Function.Injective (calculationMap p Q f hf) :=
  Q.compact_fullMap_injective f (intertwines_before p f hf)
    (a.twist (pre p)) (b.twist (pre p)) h

end BMSZ.Howe.SmoothTower
