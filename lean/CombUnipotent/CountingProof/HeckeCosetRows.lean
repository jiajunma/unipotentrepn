import CombUnipotent.CountingProof.HeckeCosetModel
import CombUnipotent.Cartans.RealParameterBasal
import Mathlib.LinearAlgebra.Pi

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- The linear equivalence taking all restrictions in the given coset coordinates. -/
def cosetRows (e : C × H ≃ G) : (G → ℂ) ≃ₗ[ℂ] (C → H → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ e).trans (LinearEquiv.curry ℂ ℂ C H)

end BMSZ.Counting.Hecke
