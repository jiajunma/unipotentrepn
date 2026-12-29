import CombUnipotent.Homogeneous.DoubleRankStrict
import CombUnipotent.Homogeneous.DoubleRankLevi
import CombUnipotent.Analysis.ThetaFiltration

/-! # From the raw orbit bound to an actual geometric sum -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic RallisRange OrbitFibre
open Stabilizer.FamilyBounds hiding GroupOf

variable {A U S : ClassicalGroup} {b : Analysis.Kind} {xs ys : DualPart} {q : Signs}

open Analysis.StarExact.Decay Analysis.QuotientDual PolynomialImage
open Theory
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)} {F : Layers A.V E}

variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
variable (d : A.CoverData)

/-- The input on the smaller classical group can be supplied by a
single orbit bound on a good filtration. The resulting signed
reading works for all good filtrations, including those left
invariant by a commuting action. -/
theorem geometricSum_bounded (c : SmoothModerate A π)
    (hg : InductionStep.Genuine A.native.defining π)
    (hs : Boundary.Supported d (DualPart.momentDescent xs (q.1+q.2)) π) :
    ∃! z, (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has π z ∧
      ∀ {F : Layers A.V E} (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F),
        geometricSum h a u d g.compact = doubleFactor b •
          ((1 : ℂ) ⊗ₜ[ℤ] inductionMap b.dual (kappa b xs.sum (q.1+q.2)) z) := by
  obtain ⟨F,f,n,hn⟩ := hs
  have := c.poly
  have := c.separated
  have := Polarized.graded_noetherian f
  let O := orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))
  have hr : ranked d (DualPart.momentDescent xs (q.1+q.2)) (⇑π) (O.weak F.Gr n) :=
    ⟨F,f,n,hn,fun _ _ ↦ inferInstance,rfl⟩
  have hw := Weak.actual_of_rank d _ hg (Weak.adjoint d c.strong) c.strong c.admits hr
  refine ⟨_,⟨hw,fun g ↦ geometricSum_actual d h a u hg hw g⟩,?_⟩
  intro z hz
  exact (Weak.actual _ _).equiv hz.1 hw (ContinuousLinearEquiv.refl ℂ E) (fun _ _ ↦ rfl)

/-- A strictly smaller source gives zero in each summand of the
geometric test on every filtration. No target bound is needed. -/
theorem geometricSum_smaller (c : SmoothModerate A π)
    (hg : InductionStep.Genuine A.native.defining π)
    (hs : Boundary.Supported d ys π)
    (he : ∃ n, (ys.drop n).sum < ((DualPart.momentDescent xs (q.1+q.2)).drop n).sum)
    (hb : ∀ n, (ys.drop n).sum ≤ ((DualPart.momentDescent xs (q.1+q.2)).drop n).sum)
    (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F) :
    (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has π 0 ∧
      (∀ i δ, geometricTest h a u d g.compact i δ = 0) ∧ geometricSum h a u d g.compact = 0 := by
  obtain ⟨z,⟨hz,_⟩,_⟩ := geometricSum_bounded h a u d c hg (hs.mono hb)
  obtain ⟨hz',e⟩ := geometricTest_strict h a u d hg hz g hs he
  exact ⟨hz' ▸ hz,e,Finset.sum_eq_zero (fun i _ ↦ e (memberSignature i) i.val.2)⟩

end BMSZ.Homogeneous
