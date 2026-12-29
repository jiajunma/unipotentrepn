import CombUnipotent.Homogeneous.CoverRegular

/-! # Orbit algebras on the actual matrix orbits of the cover -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V] (s : Cover G C)
variable (O : OrbitRanks V xs) (i : O.points)

/-- The orbit coordinates are pulled back from the endomorphism
space by conjugation. -/
def orbitFunction (x : Module.End ℂ V) (g : G) := (s.rep g).conj x

def orbitRing (x : Module.End ℂ V) : CoordAlg ℂ G :=
  linearSymbols (K := ℂ) (orbitFunction s x)

theorem orbit_finite (x : Module.End ℂ V) : Algebra.FiniteType ℂ (orbitRing s x) :=
  linearSymbols_finite (K := ℂ) _

theorem orbit_poly (x : Module.End ℂ V) :
    PolynomialVector (coverRing s) (orbitFunction s x) := by
  let hm := LinearMap.mul ℂ (Module.End ℂ V)
  have e : orbitFunction s x = (fun g ↦
      (s.rep g).toLinearMap * x * (s.rep g⁻¹).toLinearMap) := by
    funext g
    rw [map_inv]
    rfl
  rw [e]
  exact ((matrix_polynomial s).linear (hm.flip x)).bilinear (polynomial_inverse s) hm

omit [FiniteDimensional ℂ V] in
theorem orbit_left (x : Module.End ℂ V) (g : G) :
    RegularPull (orbitRing s x) (orbitRing s x) (fun y ↦ g * y) := by
  apply RegularPull.of_linear
  have e : (fun y ↦ orbitFunction s x (g * y)) =
      (fun y ↦ (s.rep g).conj (orbitFunction s x y)) := by
    funext y
    unfold orbitFunction
    rw [map_mul]
    rfl
  rw [e]
  exact (polynomial_linearSymbols (K := ℂ) _).linear (s.rep g).conj.toLinearMap

theorem orbit_fibres (g h : G) :
    evalAt (orbitRing s (O.matrix i)) g = evalAt (orbitRing s (O.matrix i)) h ↔
      g⁻¹ * h ∈ Stabilizer.groupAt s O i := by
  unfold orbitRing
  rw [eval_linearSymbols,← QuotientGroup.eq,coset_iff]
  rfl

theorem classical_orbit {s : Cover G C} (hs : AC.ClassicalCover s) :
    OrbitAlgebra (Stabilizer.groupAt s O i) (orbitRing s (O.matrix i)) (coverRing s) :=
  ⟨cover_group hs,(orbit_poly s _).symbols_le_of_linear,orbit_fibres s O i,orbit_left s _⟩

theorem stabilizer_group {s : Cover G C} (hs : AC.ClassicalCover s) :
    GroupCoords (symbols (fun u : Stabilizer.groupAt s O i ↦ Stabilizer.coordinates s u.val)) :=
  (classical_orbit O i hs).stabilizer

end BMSZ.Homogeneous
