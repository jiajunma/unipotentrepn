import CombUnipotent.Annihilator.Coherent

/-! # Simple roots and generation on the whole Cartan dual -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV

variable {D : LieData} {B : Flag D}

/-- Simple roots of the ambient system, as opposed to those of the
possibly smaller integral root system. -/
def Flag.Roots.simples (R : B.Roots) := {a : R.positive // R.simpleIntegral 0 a}

def Flag.Roots.Generated (R : B.Roots) :=
  Subgroup.closure (Set.range fun a : R.simples ↦ R.reflection a.val) = ⊤

end BMSZ.Counting.Continuation.AV
