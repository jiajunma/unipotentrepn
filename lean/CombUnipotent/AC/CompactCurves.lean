import CombUnipotent.AC.ArcCoordinates
import CombUnipotent.Analysis.IntegralLeviVelocity

/-! # Curves in the compact matrix group and its stabilizers -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Analysis.SectionTen.Moment
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}

def matrixCover (Q : ClassicalSpace V) : Cover Q.complexK Q where
  rep := Q.complexK.subtype
  compact := fun g ↦ g.prop
  onto := fun g hg ↦ ⟨⟨g,hg⟩,rfl⟩
  vacuum := 1

variable [FiniteDimensional ℂ V] {x p : Module.End ℂ V}

theorem curve_in (hp : p ∈ central Q x) :
    ∃ c : ℂ → isotropy Q x, c 0 = 1 ∧ Variation (fun t ↦ (c t).val.toLinearMap) p := by
  obtain ⟨k,hk⟩ := curve_exists (matrixCover Q) hp
  let c (t : ℂ) : isotropy Q x := ⟨(k t).val,(k t).prop,hk.central t⟩
  exact ⟨c,Subtype.ext (congrArg (fun a : Q.complexK ↦ a.val) hk.origin),hk.velocity⟩

theorem curve_group (hp : p ∈ Q.k) :
    ∃ c : ℂ → Q.complexK, c 0 = 1 ∧ Variation (fun t ↦ (c t).val.toLinearMap) p := by
  have hs : p ∈ central Q 0 := mem_central.mpr ⟨hp,Commute.zero_right _⟩
  obtain ⟨k,hk⟩ := curve_exists (matrixCover Q) hs
  exact ⟨k,hk.origin,hk.velocity⟩

theorem inverse_curve {c : ℂ → Q.complexK}
    (h : Variation (fun t ↦ (c t).val.toLinearMap) p) (hp : p ∈ Q.g) :
    Variation (fun t ↦ (c t).val.symm.toLinearMap) (-p) := by
  have hi (t) : (c t).val.symm.toLinearMap = Q.bilAdjoint Q (c t).val.toLinearMap := by
    apply Q.bilAdjoint_unique
    intro v w
    obtain ⟨u,rfl⟩ := (c t).val.surjective w
    change Q.B ((c t).val v) ((c t).val u) = Q.B v ((c t).val.symm ((c t).val u))
    rw [(c t).prop.1,LinearEquiv.symm_apply_apply]
  have he : -p = Q.bilAdjoint Q p := by
    apply Q.bilAdjoint_unique
    intro v w
    rw [LinearMap.neg_apply,map_neg]
    exact eq_neg_of_add_eq_zero_left (hp _ _)
  simp only [hi,he]
  intro v l
  exact Isometry.variation_test h ((l.comp (LinearMap.applyₗ v)).comp (Q.bilAdjoint Q))

end BMSZ.AC.Boundary
