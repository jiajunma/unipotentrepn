import CombUnipotent.Homogeneous.ClosedStabilizer
import CombUnipotent.Homogeneous.Orbits

/-! # The coordinate algebra of a compact cover and its linear functions -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

/-- Matrix coordinates, the vacuum character and its inverse. -/
def coverRing (s : Cover G C) : CoordAlg ℂ G := symbols (Stabilizer.coordinates s)

theorem cover_finite [FiniteDimensional ℂ V] (s : Cover G C) :
    Algebra.FiniteType ℂ (coverRing s) :=
  linear_symbols_finite (v := fun g ↦ (s.rep g).toLinearMap) (fun _ _ ↦ rfl)

theorem matrix_polynomial (s : Cover G C) :
    PolynomialVector (coverRing s) (fun g ↦ (s.rep g).toLinearMap) :=
  symbols_vector (fun _ _ ↦ rfl)

theorem vacuum_mem (s : Cover G C) : (fun g ↦ s.vacuum g) ∈ coverRing s :=
  symbol_mem (Stabilizer.coordinates s) (.inr true)

theorem vacuum_inv_mem (s : Cover G C) : (fun g ↦ s.vacuum g⁻¹) ∈ coverRing s :=
  symbol_mem (Stabilizer.coordinates s) (.inr false)

variable {χ : coverRing s →ₐ[ℂ] ℂ} {L : Module.End ℂ V}

theorem matrix_value (h : VectorValue χ (fun g ↦ (s.rep g).toLinearMap) L)
    (p : Analysis.SectionTen.Moment.Poly V) :
    HasValue χ (fun g ↦ ev (s.rep g).toLinearMap p) (ev L p) :=
  HasValue.substitute (χ := χ) (ι := Coordinate V)
    (r := fun g (l : Coordinate V) ↦ l (s.rep g).toLinearMap)
    (z := fun l ↦ l L) (fun l ↦ h l) p

theorem form_at_character [FiniteDimensional ℂ V]
    (h : VectorValue χ (fun g ↦ (s.rep g).toLinearMap) L) (x y : V) :
    C.B (L x) (L y) = C.B x y :=
  ((h.apply x).bilinear (h.apply y) C.B).of_eq (HasValue.constant _ _)
    (fun g ↦ (s.compact g).1 x y)

theorem cartan_at_character [FiniteDimensional ℂ V]
    (h : VectorValue χ (fun g ↦ (s.rep g).toLinearMap) L) (x : V) :
    C.L (L x) = L (C.L x) :=
  ((h.apply x).linear C.L).of_eq (h.apply (C.L x)) (fun g ↦ (s.compact g).2 x)

end BMSZ.Homogeneous
