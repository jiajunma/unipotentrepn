import CombUnipotent.Homogeneous.MatrixProjection
import CombUnipotent.Homogeneous.MatrixDescent

/-! # The descended regular representation of the matrix stabilizer -/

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

theorem twist_polynomial [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)
    (h : GenuineFibre s O i ρ)
    (ha : Stabilizer.Polynomial (Stabilizer.groupAt s O) (Stabilizer.coordinates s) ρ)
    (v : X) (l : Module.Dual ℂ X) :
    ∃ P : Moment.Poly V, ∀ g, l (vacuumTwist ρ g v) = ev (s.rep g.val).toLinearMap P := by
  obtain ⟨F,hF,he⟩ := ha v
  obtain ⟨q,hq⟩ := (Expression.smul (Scalar.coord (Sum.inr true)) hF).profile l
  have he' (g : Stabilizer.groupAt s O i) :
      MvPolynomial.eval (Stabilizer.coordinates s g.val) q = l (vacuumTwist ρ g v) := by
    simp only [hq,he g]
    rfl
  have hr := QuadraticExpansion.polynomial hs q
  obtain ⟨P,hP⟩ := hr.descend hs (kernel_le s O i) (by
    intro g j hgj
    rw [he' g,he' j,twist_equal hs h hgj])
  exact ⟨P,fun g ↦ (he' g).symm.trans (hP g)⟩

variable (hs : AC.ClassicalCover s) (h : GenuineFibre s O i ρ)

include hs h in
theorem twist_descends :
    ∃ σ : MatrixGroup C O i →* Module.End ℂ X,
      ∀ g, σ (matrixProjection s O i g) = vacuumTwist ρ g := by
  choose j hj using matrixProjection_onto s O i
  let σ (a : MatrixGroup C O i) := vacuumTwist ρ (j a)
  have he (g) : σ (matrixProjection s O i g) = vacuumTwist ρ g :=
    twist_equal hs h (congrArg Subtype.val (hj _))
  refine ⟨⟨⟨σ,?_⟩,?_⟩,he⟩
  · have hu := he 1
    rwa [map_one,map_one] at hu
  rintro a b
  obtain ⟨g,rfl⟩ := matrixProjection_onto s O i a
  obtain ⟨k,rfl⟩ := matrixProjection_onto s O i b
  change σ (_ * _) = σ _ * σ _
  rw [← map_mul,he,he,he,map_mul]

def matrixTwist : MatrixGroup C O i →* Module.End ℂ X :=
  (twist_descends hs h).choose

theorem matrixTwist_apply (g) :
    matrixTwist hs h (matrixProjection s O i g) = s.vacuum g.val • ρ g :=
  (twist_descends hs h).choose_spec g

theorem matrixTwist_regular [FiniteDimensional ℂ V]
    (ha : Stabilizer.Polynomial (Stabilizer.groupAt s O) (Stabilizer.coordinates s) ρ)
    (v : X) (l : Module.Dual ℂ X) :
    ∃ P : Moment.Poly V, ∀ a, l (matrixTwist hs h a v) = ev a.val.toLinearMap P := by
  obtain ⟨P,hP⟩ := twist_polynomial hs h ha v l
  refine ⟨P,fun a ↦ ?_⟩
  obtain ⟨g,rfl⟩ := matrixProjection_onto s O i a
  rw [matrixTwist_apply]
  exact hP g

end BMSZ.Homogeneous
