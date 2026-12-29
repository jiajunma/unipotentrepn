import CombUnipotent.Annihilator.BorelSupport

/-!
# Geometric inputs before the Springer correspondence

The primitive ideal theorem names no Weyl representation. The slice
dimension input concerns the geometry of the flag, without reference to
any primitive ideal. The filtered estimate is for a single vector.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}

namespace LieData

/-- The central reduction case of Ginzburg's irreducibility theorem. -/
def SingleOrbit (D : LieData) : Prop :=
  D.Reductive → ∀ (χ : BMSZ.Theory.TypeAPacket.Character D.U) (J : TwoSidedIdeal D.U),
    PrimitiveAt χ J → ∃ O : D.Orbit, D.pbw.variety J = O.variety

def OrbitSeparation (D : LieData) : Prop :=
  D.Reductive → ∀ O T : D.Orbit, O.variety ⊆ T.variety → O.dimension = T.dimension → O = T

end LieData

/-- The half dimension theorem, including boundary orbits of the slice. -/
def Flag.Roots.SliceDimension (R : B.Roots) : Prop :=
  ∀ O : D.Orbit, O.dimension = 2*O.half ∧ O.half ≤ R.positive.card ∧
    DualSpace.dim (B.slice O) = O.half

namespace PBW
variable {A E : Type} [Ring A] [Algebra ℂ A] [AddCommGroup E] [Module ℂ E]
    (P : PBW E A)

def onVector (M : Fibre A) (v : M.V) : A →ₗ[ℂ] M.V where
  toFun a := M.d a v
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

/-- Only the upper bound in the graded Hilbert dimension criterion is needed. -/
def CyclicGrowth [FiniteDimensional ℂ E] : Prop :=
  ∀ (M : Fibre A) (v : M.V), ∃ C : ℕ, ∀ k : ℕ,
    finrank ℂ ((P.filt.V ^ k).map (onVector M v)) ≤ C * (k+1)^DualSpace.dim (P.cyclic M v)

end PBW
end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

class PrimitiveOrbit (D : LieData) : Prop where
  irreducible : D.SingleOrbit

class OrbitalSlices {D : LieData} {B : Flag D} (R : B.Roots) : Prop where
  separation : D.OrbitSeparation
  slices : R.SliceDimension

class CyclicEstimate {A E : Type} [Ring A] [Algebra ℂ A] [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (P : PBW E A) : Prop where
  upper : P.CyclicGrowth

end BMSZ.LocalAssumptions
