import CombUnipotent.Homogeneous.DoubleRankActual
import CombUnipotent.Homogeneous.DoubleRankRange

/-! # Recovering the integral induction formula from the full geometric comparison -/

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
  {π : A.G →* (E →L[ℂ] E)} {F : Layers A.V E}
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : U.G →* (Y →L[ℂ] Y)} {z : SYD.Cycle}

variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
variable (d : A.CoverData) (d' : U.CoverData)

/-- Complexification and the doubled test factor together lose no
integer coefficient, including in the two orthogonal cases. -/
theorem integral_test_injective (b : Analysis.Kind) :
    Function.Injective (fun x : SYD.Cycle ↦
      doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] x)) := by
  intro x y hxy
  apply integral_test_cancel b
  intro i
  rw [← integral_test_coefficient b x i,← integral_test_coefficient b y i]
  rw [show doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] x) =
    doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] y) from hxy]

/-- On a fixed actual representation the full comparison of 10.5
is equivalent to the individual integral multiplicities of (9.38).
The right side includes existence of the bounded target reading. -/
theorem geometricSum_iff (hg : InductionStep.Genuine A.native.defining π)
    (ha : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has π z)
    (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F) :
    (∃! y, (Weak.actual d' (doubledOrbit b xs (q.1+q.2))).has ρ y ∧
      geometricSum h a u d g.compact = doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] y)) ↔
    (Weak.actual d' (doubledOrbit b xs (q.1+q.2))).has ρ
      (inductionMap b.dual (kappa b xs.sum (q.1+q.2)) z) := by
  rw [geometricSum_actual d h a u hg ha g]
  constructor
  · rintro ⟨y,⟨hy,he⟩,_⟩
    rw [integral_test_injective b he]
    exact hy
  intro ht
  refine ⟨_,⟨ht,rfl⟩,?_⟩
  intro y hy
  exact (integral_test_injective b hy.2).symm

/-- Any two target realizations satisfying the same geometric
comparison have equal readings, even on different spaces. -/
theorem normalized_readings_equal {x y : SYD.Cycle} {S : ℂ ⊗[ℤ] SYD.Cycle}
    (hx : S = doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] x))
    (hy : S = doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] y)) : x = y :=
  integral_test_injective b (hx.symm.trans hy)

end BMSZ.Homogeneous
