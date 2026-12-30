import CombUnipotent.LeviExtension.RestrictionRecovery

/-! # Finite left translates of the restrictions of regular functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct


open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} [TopologicalSpace s.realCompact]
  [FiniteDimensional ℂ V] (hc : CompactCoordinates s) (hs : ClassicalCover s)

def realValue (b : CoverRing.ring s) : C(s.realCompact,ℂ) :=
  ⟨_,(regular_sheet hs b.property).continuous hc⟩

variable [IsTopologicalGroup s.realCompact]

theorem realValue_finite (b : CoverRing.ring s) :
    FiniteDimensional ℂ (Howe.orbit (left s.realCompact) (realValue hc hs b)) := by
  obtain ⟨p,q,hp,hq,h⟩ := split_sheets hs b.property
  let u : C(s.realCompact,ℂ) := ⟨_,on_compact hc hp⟩
  let v : C(s.realCompact,ℂ) := ⟨_,on_compact hc hq⟩
  have he : realValue hc hs b = u + compactVac hc * v := ContinuousMap.ext fun k ↦ h k.val
  rw [he]
  have hu := Module.Finite.iff_fg.mp (matrix_finite hp u fun _ ↦ rfl)
  have hv := Module.Finite.iff_fg.mp (matrix_finite hq v fun _ ↦ rfl)
  have hc' := Module.Finite.iff_fg.mp (vacuum_finite hc)
  apply finite_in _ (hu.sup (hc'.mul hv))
  intro k
  rw [map_add,left_mul]
  exact Submodule.add_mem_sup (Howe.orbit_mem _ _ _)
    (Submodule.mul_mem_mul (Howe.orbit_mem _ _ _) (Howe.orbit_mem _ _ _))

/-- Translation before restricting to the compact real subgroup. -/
def translateRegular (k : G) : End ℂ (CoverRing.ring s) where
  toFun b := ⟨_,regular_translate hs k⁻¹ b.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [TopologicalSpace s.realCompact] [IsTopologicalGroup s.realCompact] in
theorem translateRegular_apply (k : G) (b : CoverRing.ring s) (x : G) :
    (translateRegular hs k b).val x = b.val (k⁻¹*x) := rfl

end BMSZ.Theory.LeviExtension.CompactBase
