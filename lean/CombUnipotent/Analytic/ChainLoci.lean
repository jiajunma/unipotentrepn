import CombUnipotent.Orbit.PolynomialRank
import CombUnipotent.Orbit.JordanSimilarity

/-! # General linear conjugacy in the polynomial topology -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ.Orbit Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The full similarity orbit, without a form or a determinant condition. -/
def chainOrbit (T : Module.End ℂ V) : Set (Module.End ℂ V) :=
  {U | ∃ f : V ≃ₗ[ℂ] V, ∀ x, U (f x) = f (T x)}

/-- Closure in the polynomial topology on endomorphisms. -/
def chainClosure (T : Module.End ℂ V) : Set (Module.End ℂ V) :=
  @closure _ (Zariski.topology (Module.End ℂ V)) (chainOrbit T)

/-- The rank bound imposed by the given endomorphism. -/
def chainRankCeiling [FiniteDimensional ℂ V] (T : Module.End ℂ V) : Set (Module.End ℂ V) :=
  {U | ∀ i, powerRank U i ≤ powerRank T i}

/-- The regular nilpotent locus, including the orbit on the zero space. -/
def chainRegular (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : Set (Module.End ℂ V) :=
  {T | IsNilpotent T ∧ finrank ℂ (ker T) ≤ 1}

end BMSZ.Counting.Analytic
