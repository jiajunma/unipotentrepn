import CombUnipotent.Annihilator.PairSeries

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}
    {I : TwoSidedIdeal D.U} {Z : Subgroup S.K.G} {χ : Z → ℂ}
    {X Y U V : HCModule S} {l : List (HCModule S)} {L Ω : Type}

/-- The quotient map is bijective if the left term is zero. -/
theorem series_projected (j : U.M.V →ₗ[ℂ] X.M.V) (p : X.M.V →ₗ[ℂ] Y.M.V) (hs : Function.Surjective p) (hk : LinearMap.ker p = LinearMap.range j) (hz : Subsingleton U.M.V) : Function.Bijective p := by
  refine ⟨?_, hs⟩
  rw [← LinearMap.ker_eq_bot, hk, LinearMap.range_eq_bot]
  apply LinearMap.ext
  intro u
  rw [LinearMap.zero_apply, hz.elim u 0, map_zero]

end BMSZ.Counting.Continuation.AV.Packet
