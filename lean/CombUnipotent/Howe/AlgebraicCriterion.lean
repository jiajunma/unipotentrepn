import CombUnipotent.Howe.TensorRelation
import CombUnipotent.Howe.AlgebraicDetector
import CombUnipotent.Analysis.IntegralTenSchur

/-!
# Finite length from good filtration and algebraic compact multiplicities

The polynomial is uniform on the full algebraic module. The compact
detector applies to all its subquotients before any completion. The
scale parameter for the Cartan axes does not change the matrix pair.
-/

noncomputable section
namespace BMSZ.AC

open Module LinearMap Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra
open scoped ComplexConjugate

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X]
  {Q : ClassicalSpace V} {s : Cover G Q} {R : Signature}

open Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open MeasureTheory
namespace HC
variable [FiniteDimensional ℂ V] (M : HC s X)

theorem detector (hs : ClassicalCover s) (hf : FiniteTypes M.K)
    (ha : WellFounded ((· > ·) : M.Parts → _ → Prop)) (R : Signature) :
    ∃ B : Submodule ℂ X, FiniteDimensional ℂ B ∧
      StrictMono (fun U : M.Parts ↦ U.val.comap B.subtype) := by
  obtain ⟨_,_,_,_,_,hc⟩ := hs.topology
  letI := borel s.realCompact
  have : BorelSpace s.realCompact := ⟨rfl⟩
  let dk := Measure.haar (G := s.realCompact)
  have := compact_right dk
  have := Analysis.Positive.ClassicalRoots.inversion dk
  obtain ⟨A⟩ := CartanAxes.exists_axes Q R
  obtain ⟨p,hp,he,hw⟩ := hs.axis_chart A hc
  have hr : weakContinuous M.onCompact := M.reg.weak hc
  have ht : FiniteTypes M.onCompact := M.reg.real_finiteTypes hs.sheets hf
  refine detector_of_tensor {U | M.Invariant U} hr M.finite_orbits ht
    (fun U k ↦ U.prop.1 k.val) dk (definingCompact s) p (fun i ↦ (A.a i).val)
    (fun i ↦ M.realD (A.a i)) Q.S (A.tensor M.realD) (mass_pos R) hp hw hc.defining
    (fun i ↦ (he i).defining) (fun i ↦ M.compact_velocity hs hc (hp i) (A.fixed i) (he i))
    (fun i ↦ Q.trace_g (A.a i).prop.1) ?_ (defining_compact_laplace A)
    (M.compact_laplace A) Q.S_sq defining_grading (M.tensor_relation A hs.sheets hf ha)
    (M.tensor_onCompact A) (A.tensor_mirror M.realD) (M.tensor_parts A)
  intro i j
  rw [A.compact_trace]
  by_cases h : i = j <;> simp [h]

theorem finiteLength_of_acc (hs : ClassicalCover s)
    (h : WellFounded ((· > ·) : M.Parts → _ → Prop)) (hf : FiniteTypes M.K) :
    M.FiniteLength := by
  -- The detector works for every positive scale mass R. Here it is two.
  exact ⟨h,dcc_of_detection {U | M.Invariant U} (M.detector hs hf h ⟨.D,0,0,rfl⟩)⟩

theorem finiteLength_of_good (hs : ClassicalCover s) {F : Layers V X} (hF : Good F M.K)
    (ha : ∀ u, F.act u = M.D (direction Q u)) (hf : FiniteTypes M.K) : M.FiniteLength :=
  M.finiteLength_of_acc hs (M.good_ascending hF ha) hf

def AlgebraicCriterion : Prop :=
  ClassicalCover s → ∀ F : Layers V X, Good F M.K →
    (∀ u, F.act u = M.D (direction Q u)) →
    (∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
      (τ : G →* Module.End ℂ Y), FiniteDimensional ℂ (compactMaps τ M.K)) → M.FiniteLength

theorem algebraic_criterion : M.AlgebraicCriterion :=
  fun hs _ hF ha hf ↦ M.finiteLength_of_good hs hF ha
    (finiteTypes_iff.mpr fun {_} _ _ _ τ ↦ hf _ τ)

end HC
end BMSZ.AC
