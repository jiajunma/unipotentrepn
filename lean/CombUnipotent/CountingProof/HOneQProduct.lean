import CombUnipotent.CountingProof.HeckeComponent
import CombUnipotent.CountingProof.HOneQSum

noncomputable section

namespace BMSZ.Counting.Hecke

open Module BMSZ.Counting.Continuation
open scoped Classical

variable {G I V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ G V) (d : Basis I ℂ V) (o : I)

/-- The ambient product in coordinates. -/
theorem basedEntry_mul [Fintype I] (g h : G) (j k : I) : basedEntry ρ d (g * h) j k = ∑ i : I, basedEntry ρ d h j i * basedEntry ρ d g i k := by
  unfold basedEntry
  rw [map_mul]
  change d.repr (ρ g (ρ h (d j))) k = _
  exact basedEntry_apply ρ d g (ρ h (d j)) k

end BMSZ.Counting.Hecke
