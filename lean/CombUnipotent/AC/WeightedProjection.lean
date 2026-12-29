import CombUnipotent.AC.WeightedTrace
import CombUnipotent.AC.LaurentProjection

/-! # The actual quotient map on each weighted level -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial BMSZ.AC.Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

open Filtered Filtered.Natural
variable {M : HC s X} (F : HC.Filtration M)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hs : ClassicalCover s)

namespace Model

abbrev imageRaising := (Z.presentation M F.agrees).raising Z.onto Z.tgt

abbrev imageLevels :=
  atOffset (Z.imageRaising F).layers ((Z.presentation M F.agrees).exhaustive F.good) 0

theorem image_level (n : ℕ) :
    (Fock.level F.levels (TensorProduct.mk ℂ (Pol ι) X) n).map (Z.relations M).mkQ =
      Fock.level F.levels (Z.q M) n := by
  unfold Fock.level
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext y
  constructor
  · rintro ⟨_,⟨j,m,p,x,h,rfl⟩,rfl⟩
    exact ⟨j,m,p,x,h,rfl⟩
  rintro ⟨j,m,p,x,h,rfl⟩
  exact ⟨_,⟨j,m,p,x,h,rfl⟩,rfl⟩

def weightedProjection : Arrow (Z.weighted F) (Z.imageLevels F) where
  base := (Z.relations M).mkQ
  maps i x hx := by
    change _ ∈ Fock.level F.levels (Z.q M) (i-0).toNat
    rw [← Z.image_level F]
    exact ⟨x,hx,rfl⟩

theorem weighted_image (i : ℤ) :
    ((Z.weighted F).piece i).map (Z.weightedProjection F).base =
      (Z.imageLevels F).piece i :=
  Z.image_level F (i-0).toNat

theorem weightedProjection_tmul (p : Pol ι) (x : X) :
    (Z.weightedProjection F).base (p ⊗ₜ[ℂ] x) = Z.q M p x := rfl

theorem projection_onto : Function.Surjective (Z.weightedProjection F).lift :=
  Relative.filtered_onto _ (Z.weighted_image F)

end Model

end BMSZ.AC
