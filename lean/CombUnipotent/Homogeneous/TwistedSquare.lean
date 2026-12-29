import CombUnipotent.Homogeneous.MatrixSubspaces
import CombUnipotent.Homogeneous.HalfTrace
import CombUnipotent.Analysis.IntegralLeviSpace

/-! # The operator square test along arbitrary projected curves -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Stabilizer.groupAt s O i →* Module.End ℂ X}
variable {p : Module.End ℂ V} {k : ℂ → G}

theorem HalfTrace.variation (ht : HalfTrace s O i ρ) (hp : p ∈ central C (O.matrix i))
    (hk : LiftedCurve s (O.matrix i) p k) :
    Variation (fun z ↦ ρ (curveAt s O i hk z))
      ((tr (ad p) (central C (O.matrix i)) / 2) • 1) := by
  intro v l
  rw [LinearMap.smul_apply,one_apply_eq_self,map_smul,smul_eq_mul]
  exact ht p hp k hk v l

variable [FiniteDimensional ℂ X]

theorem HalfTrace.square (ht : HalfTrace s O i ρ) (hp : p ∈ central C (O.matrix i))
    (hk : LiftedCurve s (O.matrix i) p k) :
    Variation (fun z ↦ ρ (curveAt s O i hk z) ^ 2)
      (tr (ad p) (central C (O.matrix i)) • 1) := by
  have he : curveAt s O i hk 0 = 1 := Subtype.ext hk.origin
  have h₀ : ρ (curveAt s O i hk 0) = 1 := by rw [he,map_one]
  have hv := (ht.variation hp hk).square h₀
  rwa [← add_smul,add_halves] at hv

variable [FiniteDimensional ℂ V]

theorem matrixTwist_variation (hs : AC.ClassicalCover s) (h : GenuineFibre s O i ρ)
    (ht : HalfTrace s O i ρ) (hp : p ∈ central C (O.matrix i)) (hk : Curve s (O.matrix i) p k) :
    Variation (fun z ↦ ((s.vacuum (k z))⁻¹ ^ 2) •
      (matrixTwist hs h ⟨s.rep (k z),s.compact _,hk.central z⟩)^2)
      (tr (ad p) (central C (O.matrix i)) • 1) := by
  obtain ⟨j,hj,he⟩ := lift_curve hs hk
  obtain ⟨P,hP⟩ := hs.square
  have eq (z) : matrixProjection s O i (curveAt s O i hj z) =
      ⟨s.rep (k z),s.compact _,hk.central z⟩ := Subtype.ext (he z)
  have hv (z) : (s.vacuum (k z))⁻¹ ^ 2 = (s.vacuum (curveAt s O i hj z).val)⁻¹ ^ 2 := by
    change _ = (s.vacuum (j z))⁻¹ ^ 2
    rw [inv_pow,inv_pow,← hP,← hP,he z]
  simp_rw [← eq,hv,matrixTwist_square hs h]
  exact ht.square hp hj

end BMSZ.Homogeneous
