import CombUnipotent.LeviExtension.BaseInvariant

/-! # Regular coefficients on both sheets and on the real compact subgroup -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct


open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {s : Cover G Q}

theorem regular_sheet (hs : ClassicalCover s) {b : G → ℂ} (hb : b ∈ CoverRing.ring s) :
    SheetCoefficient s b := by
  obtain ⟨p,q,hp,hq,h⟩ := split_sheets hs hb
  obtain ⟨a,ha⟩ := matrix_polynomial ((square_matrix hs).smul hq)
  obtain ⟨c,hc⟩ := matrix_polynomial hp
  refine ⟨a,c,fun g ↦ ?_⟩
  rw [ha,hc,h,smul_eq_mul,pow_two]
  ring

theorem regular_dense (hs : ClassicalCover s) {b d : G → ℂ}
    (hb : b ∈ CoverRing.ring s) (hd : d ∈ CoverRing.ring s)
    (he : ∀ k : s.realCompact, b k.val = d k.val) : b = d :=
  funext fun g ↦ sub_eq_zero.mp
    (((regular_sheet hs hb).sub (regular_sheet hs hd)).dense hs.sheets
      (fun k ↦ sub_eq_zero.mpr (he k)) g)

theorem regular_translate (hs : ClassicalCover s) (a : G)
    {b : G → ℂ} (hb : b ∈ CoverRing.ring s) :
    (fun g ↦ b (a*g)) ∈ CoverRing.ring s := by
  obtain ⟨p,q,hp,hq,h⟩ := split_sheets hs hb
  simp_rw [h,map_mul]
  let A := CoverRing.ring s
  exact A.add_mem (matrix_regular (hp.left a))
    (A.mul_mem (A.mul_mem (A.algebraMap_mem (s.vacuum a))
      (CoverRing.coord s (.inr true)).prop) (matrix_regular (hq.left a)))

end BMSZ.Theory.LeviExtension.CompactBase
