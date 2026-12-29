import CombUnipotent.Analysis.NativeRallisDilationNormalize

/-! # Concentration in every native normalized scalar series -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]


section
variable {ψ : u.frame.native.large →* ℂ} {t : ℝ} (hψ : PowerControl ψ t)
    {Y : Sections R} (B : ScalarSection u ψ Y)

include hψ

theorem concentrates_in_of_control (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X) :
    Concentrates B := by
  obtain ⟨Y',⟨B'⟩⟩ := Directional.reciprocal_exists B hψ.continuous
  obtain ⟨b,hb⟩ := reciprocal_point B' hψ.continuous
  obtain ⟨y,c,H,hy,hc,hH,h⟩ := estimates_of_control B B' b e hψ hb
  obtain ⟨_,hd,_,D,hD,hr⟩ := regularity e
  have hs' := ((B'.full _).mp ⟨b,rfl⟩).1
  have he : Covariant (fun m : wall u ↦ restricted ψ m⁻¹) (B'.compact b) := by
    intro m x
    rw [covariant B' b m x,restricted_inv hψ.continuous]
  obtain ⟨C,hC,hv'⟩ := hr (restricted ψ) (B'.compact b) hs' he hb
  refine ⟨y,(stretch u).val,weight B y B' b,D,B'.compact b,displacement e,C,c⁻¹*H,
    hy,?_,hd,hD,hC,hv',normalized_moments B y B' b hc hH h⟩
  exact ⟨c⁻¹,‖(gamma ψ 1)⁻¹‖,by positivity,norm_nonneg _,
    weight_bound B y B' b hc (fun n ↦ (h n).1)⟩

end

variable {v : MarkedCycle} (hs : Setup s xs q)
    (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    {ψ : u.frame.native.large →* ℂ} (hψ : u.frame.native.Natural ψ)
    {Y : Sections R} (B : ScalarSection u ψ Y)

include hs hv hψ

theorem concentrates_in (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X) :
    Concentrates B :=
  concentrates_in_of_control (power_control hs hv hψ) B e

theorem concentrates : Concentrates B :=
  concentrates_in hs hv hψ B (Module.finBasis ℂ u.frame.native.X).equivFun.symm

open Diagonal.Forms in
theorem concentrates_reciprocal {Y' : Sections R}
    (B' : ScalarSection u (reciprocal ψ) Y') : Concentrates B' :=
  concentrates_in_of_control (opposite_power_control hs hv hψ) B'
    (Module.finBasis ℂ u.frame.native.X).equivFun.symm

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
