import CombUnipotent.Homogeneous.DoubleRankNormalized
import CombUnipotent.Homogeneous.DoubleRankBound

/-! # Proposition 10.5 on the actual flag from an orbit bound -/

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
open Analysis.OpenCell.Compact (Direction)
open Theory.InducedUnitary Theory.SmoothInduction
open Theory.WavefrontRow.Incidence.Germs (action)
open MeasureTheory
open Theory.LeviExtension Isotropic
open Analysis.SectionTen.HarishChandra
attribute [local instance] jointModule joint_tower

/-- The preimage of the stabilizer of the real isotropic plane.
The whole kernel of the defining representation is retained. -/
def flagParabolic (U : ClassicalGroup) (P : Submodule ℂ U.V) : Subgroup U.G where
  carrier := {g | ∀ x, (U.native.defining.data.rep g).val x ∈ P ↔ x ∈ P}
  one_mem' := by
    intro x
    rw [map_one]
    exact Iff.rfl
  mul_mem' := by
    intro g k hg hk x
    rw [map_mul]
    exact (hg _).trans (hk x)
  inv_mem' := by
    intro g hg x
    have h := hg ((U.native.defining.data.rep g⁻¹).val x)
    change (U.native.defining.data.rep g * U.native.defining.data.rep g⁻¹).val x ∈ P ↔ _ at h
    rw [← map_mul,mul_inv_cancel,map_one] at h
    exact h.symm

theorem flagParabolic_kernel (P : Submodule ℂ U.V)
    {g : U.G} (hg : U.native.defining.data.rep g = 1) :
    g ∈ flagParabolic U P := by
  intro x
  rw [hg]
  exact Iff.rfl

variable {L : Type} [Group L]
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E]
  {τ : L →* (E →L[ℂ] E)}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y] [T2Space Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {P : Submodule ℂ U.V} {D : Decomposition (flagParabolic U P) U.dk}
  {M : InducedUnitary.Sections D (action τ) (action ρ)}
  {H : Type} [Group H] {p : A.G × H →* L}
variable (h : Setup b xs q) (a : A.sig = start h) (u : U.sig = finish h)
variable (d : A.CoverData) (d' : U.CoverData)

/-- Conditional comparison on the actual parabolic of the isotropic
plane. The source assumption is an annihilating power on a good
filtration. The only cycle formula required here is (9.38) on this
one normalized induction. -/
theorem double_on_flag
    (hp : Isotropic U.space P) (e : hp.adapted.space.gradingSignature = q)
    (c : CasselmanWallach d (restriction p τ))
    (hg : InductionStep.Genuine A.native.defining (restriction p τ))
    (hs : Boundary.Supported d (DualPart.momentDescent xs (q.1+q.2)) (restriction p τ))
    (m : Full M {r | Direction r})
    (h938 : ∀ z, (Weak.actual d (DualPart.momentDescent xs (q.1+q.2))).has (restriction p τ) z →
      (Weak.actual d' (induceComplex b.dual (finrank ℂ P)
        (DualPart.momentDescent xs (q.1+q.2)))).has ρ (inductionMap b.dual (finrank ℂ P) z)) :
    ∃! y, (Weak.actual d' (doubledOrbit b xs (q.1+q.2))).has ρ y ∧
      ∀ {F : Layers A.V E} (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype
          (restriction p τ) F),
        geometricSum h a u d g.compact = doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] y) := by
  obtain ⟨z,⟨hz,_⟩,_⟩ := geometricSum_bounded h a u d c.toSmoothModerate hg hs
  exact double_normalized h a u d d' hp e c hz m m (unchanged_model M) (by simp) (h938 z hz)

end BMSZ.Homogeneous
