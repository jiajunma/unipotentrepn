import CombUnipotent.Homogeneous.DoubleRankRange
import CombUnipotent.LeviExtension.InducedBound
import CombUnipotent.Analysis.NativeRallisRange

/-! # The actual doubled flag and the orbit bound from parabolic support -/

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

open Theory

open Theory.LeviExtension Isotropic
variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
include u in
theorem induction_row : RowType U.space b.dual 0 := by
  have hk : U.sig.kind = b.dual := by rw [u]; rfl
  rw [← hk]
  constructor <;> rw [U.native.matched.d]
  · cases j : U.sig.kind <;> simp [Analysis.Polar.Lie.grading,j,oddFree]
  rw [U.native.matched.eps]
  cases j : U.sig.kind <;> simp [Analysis.Polar.Lie.grading,Analysis.Polar.Lie.sign,
    Analysis.Polar.Lie.diagonal,j,quaternionic]

variable {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
  (e : hp.adapted.space.gradingSignature = q)

include hp e u in
theorem induction_rank : finrank ℂ P = kappa b xs.sum (q.1+q.2) :=
  WavefrontInduction.rank hp e (by rw [U.native.matched.signature,u]; rfl)

include hp e u a in
theorem induction_middle :
    A.space.gradingSignature = hp.adapted.space.gradingSignature :=
  induction_signature h a u hp (induction_rank h u hp e)

include hp e u in
theorem induction_shape :
    induceComplex b.dual (finrank ℂ P) (DualPart.momentDescent xs (q.1+q.2)) =
      doubledOrbit b xs (q.1+q.2) := by
  rw [induction_rank h u hp e]
  rfl

variable {E Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (E →L[ℂ] E)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers A.V E} {N : Layers U.V Y}
  {d : A.CoverData} {d' : U.CoverData}
  {z : SYD.Cycle} {R : Type} [AddCommGroup R] [Module ℂ R]

include hp e u in
/-- The rank bound on the normalized target needs only the
full support inclusion. It uses no multiplicity hypothesis. -/
theorem induction_bound (j : A.V ≃ₗ[ℂ] middle U.space P) (i : R ≃ₗ[ℂ] P)
    (hj : ∀ T ∈ A.space.g, j.conj T ∈ hp.adapted.space.g)
    (hw : (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has π z)
    (f : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F)
    (hi : SupportInclusion hp j i F d' ρ)
    (g : Layers.Good (U.native.paths d'.finite) U.native.K.subtype (⇑ρ) N) :
    Module.support (Analysis.SectionTen.Moment.Poly U.V) N.Gr ⊆ PrimeSpectrum.zeroLocus
      (Polarized.output U.space (doubledOrbit b xs (q.1+q.2)) :
        Set (Analysis.SectionTen.Moment.Poly U.V)) := by
  rw [← induction_shape h u hp e]
  exact induced_bound hp j i (induction_row h u) (induction_ranges h u hp e).1
    (h.good.descent h.part).parity (induction_dimensions h u hp e) hj hw f hi g

end BMSZ.Homogeneous
