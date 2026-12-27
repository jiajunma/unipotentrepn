import CombUnipotent.Analysis.IntegralCompareLift

/-! # Exactness for the intersection and image filtrations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Layers
open Module
open scoped Classical

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
variable (F : Layers V X) (p : X →ₗ[ℂ] Y) (b : Coordinate V → Module.End ℂ Y)
  (hb : ∀ a x, p (F.act a x) = b a (p x))

theorem cut_image (z : F.sections) (hz : (F.maps p b hb).sections z = 0) :
    ∃ w : (F.cut p.ker (F.preserves_ker p b hb)).sections,
      (F.cut_maps p.ker (F.preserves_ker p b hb)).sections w = z := by
  have hz' (n) : z.val n ∈ p.ker :=
    congrArg (fun y : (F.image p b hb).sections ↦ y.val n) hz
  obtain ⟨N,hN⟩ := z.prop.2
  exact ⟨⟨fun n ↦ ⟨z.val n,hz' n⟩,⟨z.prop.1,N,fun n hn ↦ Subtype.ext (hN n hn)⟩⟩,rfl⟩

theorem graded_exact :
    (F.cut_maps p.ker (F.preserves_ker p b hb)).induced.range =
      (F.maps p b hb).induced.ker := by
  let j := F.cut_maps p.ker (F.preserves_ker p b hb)
  let q := F.maps p b hb
  ext x
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨w,rfl⟩ := (F.cut p.ker (F.preserves_ker p b hb)).lower.mkQ_surjective y
    have hs : q.sections (j.sections w) = 0 :=
      Subtype.ext (funext (fun n ↦ (w.val n).prop))
    exact (congrArg (F.image p b hb).lower.mkQ hs).trans (map_zero _)
  · obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
    rw [Maps.induced_mk]
    intro hz
    obtain ⟨u,hu,he⟩ := F.lift_lower p b hb _ ((Submodule.Quotient.mk_eq_zero _).mp hz)
    obtain ⟨w,hw⟩ := F.cut_image p b hb (z-u) (by rw [map_sub,he,sub_self])
    refine ⟨_,(j.induced_mk w).trans ?_⟩
    change F.lower.mkQ ((F.cut_maps _ _).sections w) = _
    rw [hw,map_sub,show F.lower.mkQ u = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hu,sub_zero]

end BMSZ.Analysis.SectionTen.Moment.Layers
