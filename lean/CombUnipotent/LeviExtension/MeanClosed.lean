import CombUnipotent.LeviExtension.WittBase

/-! # Closedness of the real compact Levi in the given topology -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
variable {G : Type} [Group G] {s : Cover G Q}

/-- The subgroup on which Haar integration is performed. -/
def realLevi (s : Cover G Q) (E : Submodule ℂ V) : Subgroup s.realCompact :=
  (levi s E).comap s.realCompact.subtype

def inclusion {H : Subgroup G} (hl : levi s E ⊓ s.realCompact ≤ H) : realLevi s E →* H :=
  (s.realCompact.subtype.comp (realLevi s E).subtype).codRestrict H
    fun h ↦ hl ⟨h.prop,h.val.prop⟩

include hE in
theorem levi_closed [TopologicalSpace s.realCompact] (hc : CompactCoordinates s) :
    IsClosed (realLevi s E : Set s.realCompact) := by
  have he : (realLevi s E : Set s.realCompact) =
      ⋂ i, {k : s.realCompact | entry s (grading hE) i 1 = entry s (grading hE) i k.val} := by
    ext k
    rw [Set.mem_iInter]
    change k.val ∈ levi s E ↔ ∀ i, entry s (grading hE) i 1 = entry s (grading hE) i k.val
    rw [entries_equal,orbit_fibre,inv_one,one_mul,fixes_iff_levi hE]
  rw [he]
  exact isClosed_iInter fun i ↦ isClosed_eq continuous_const
    (on_compact hc (entry_matrix s (grading hE) i))

end BMSZ.Theory.LeviExtension.CompactBase
