import CombUnipotent.Theory.WavefrontGermDiagonalBlocks

/-! # The actual radical meets the Levi only in the identity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

theorem radical_in_blocks {g : U.G} (hg : g ∈ u.frame.native.par.N)
    (hd : InBlocks u g) : g = 1 := by
  let W := u.frame.native.W
  let B := NativeCoordinates.action u.second.e
  have hu : g ∈ W.upper := W.radical_le hg
  have h₁ (x) : B g (W.j x) = W.j x := by
    obtain ⟨y,hy⟩ := hd.2.1 x
    obtain ⟨z,hz⟩ := W.shift hu x
    have e : W.frame ((y,0),0) = W.frame ((x,z),0) := by
      simpa only [W.frame_apply,map_zero,add_zero] using hy.symm.trans hz
    have hx : y = x := congrArg (fun p ↦ p.1.1) (W.frame.injective e)
    exact hy.trans (congrArg W.j hx)
  have h₂ (z) : B g (W.dual z) = W.dual z := by
    obtain ⟨w,hw⟩ := hd.2.2 z
    obtain ⟨x,t,h⟩ := W.triangular hu (W.dual z)
    have e : W.frame ((0,0),w) = W.frame ((x,t),z) := by
      simpa only [W.frame_apply,map_zero,zero_add] using hw.symm.trans (sub_eq_iff_eq_add.mp h)
    have hz : w = z := congrArg Prod.snd (W.frame.injective e)
    exact hw.trans (congrArg W.dual hz)
  apply W.radical_faithful (show g ∈ W.radicalGroup from hg) W.radicalGroup.one_mem
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := W.frame.surjective v
  rw [map_one,W.frame_apply,map_add,map_add,h₁,W.fixed hu,h₂]
  rfl

theorem blocks_iff (g : U.G) : g ∈ Levi u ↔ InBlocks u g := by
  refine ⟨levi_blocks u,fun hg ↦ ?_⟩
  obtain ⟨l,n,rfl⟩ := factor_parabolic u g hg.1
  have hd := inBlocks_mul u (levi_blocks u ((Levi u).inv_mem l.prop)) hg
  rw [inv_mul_cancel_left] at hd
  rw [radical_in_blocks u n.prop hd,mul_one]
  exact l.prop

end BMSZ.Theory.WavefrontRow.Incidence.Germs
