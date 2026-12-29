import CombUnipotent.Symmetric.MarkedDiagonalTopology
import CombUnipotent.Symmetric.MarkedLinearFrame
import CombUnipotent.Symmetric.MarkedUnitaryFrame

/-! # Greatest compact subgroups of the ordinary matrix line centralizers -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard _root_.BMSZ.Counting.Symmetric.Marked.Frame

theorem greatest_compact_map {G H : Type*} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (e : G ≃* H) (hf : Continuous e) (hi : Continuous e.symm)
    {K : Subgroup G} (hk : IsGreatest {L : Subgroup G | IsCompact (L : Set G)} K) :
    IsGreatest {L : Subgroup H | IsCompact (L : Set H)} (K.map e.toMonoidHom) := by
  refine ⟨(show IsCompact (K : Set G) from hk.1).image hf, ?_⟩
  intro L hL
  have hc : IsCompact (L.map e.symm.toMonoidHom : Set G) :=
    (show IsCompact (L : Set H) from hL).image hi
  intro y hy
  exact ⟨e.symm y, hk.2 hc ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

variable {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W} {x : Marked n}

def LinearFrame.linear_homeomorph {q : Bool} {X : LinearData q W} (h : x.LinearFrame X B) :
    letI := matrixTopology B
    x.torus false ≃ₜ lineGroup B X.group.subtype :=
  letI := matrixTopology B
  diagonal_homeomorph h.mem_iff

theorem LinearFrame.maximal_compact {q : Bool} {X : LinearData q W} (h : x.LinearFrame X B) :
    letI := matrixTopology B
    IsGreatest {H : Subgroup (lineGroup B X.group.subtype) | IsCompact (H : Set (lineGroup B X.group.subtype))}
      ((x.circleGroup false).map h.linearEquiv.toMonoidHom) := by
  let := matrixTopology B
  exact greatest_compact_map h.linearEquiv h.linear_homeomorph.continuous
    h.linear_homeomorph.symm.continuous (x.maximal_compact false)

def UnitaryFrame.unitary_homeomorph {X : UnitaryData W} (h : x.UnitaryFrame X B) :
    letI := matrixTopology B
    x.torus true ≃ₜ lineGroup B X.group.subtype :=
  letI := matrixTopology B
  diagonal_homeomorph h.mem_iff

theorem UnitaryFrame.maximal_compact {X : UnitaryData W} (h : x.UnitaryFrame X B) :
    letI := matrixTopology B
    IsGreatest {H : Subgroup (lineGroup B X.group.subtype) | IsCompact (H : Set (lineGroup B X.group.subtype))}
      ((x.circleGroup true).map h.unitaryEquiv.toMonoidHom) := by
  let := matrixTopology B
  exact greatest_compact_map h.unitaryEquiv h.unitary_homeomorph.continuous
    h.unitary_homeomorph.symm.continuous (x.maximal_compact true)

end BMSZ.Counting.Symmetric.Marked
