import CombUnipotent.Howe.RestrictedSeparation
import CombUnipotent.Howe.AlgebraicAverage
import CombUnipotent.Analysis.IntegralTenSchur

/-!
# A common finite test for a compact-finite bidual vector

Take a kernel reproducing the bidual vector and apply its convolution
to the original representation. Every functional annihilating this
finite-dimensional image is killed by the bidual vector. This argument
requires finite compact multiplicities only on the original module.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
open MeasureTheory Analysis.QuotientDual

variable [FiniteDimensional ℂ V] (M : HC s X) (hs : ClassicalCover s)

set_option synthInstance.maxHeartbeats 180000 in
set_option maxHeartbeats 1200000 in
theorem bidual_test (hm : FiniteTypes M.K) (f : (M.restrictedDual hs).restricted) :
    ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧
      ∀ l : M.restricted, (∀ x ∈ S, l.val x = 0) → f.val l = 0 := by
  obtain ⟨_,_,_,_,_,hc⟩ := hs.topology
  let := borel s.realCompact
  have : BorelSpace s.realCompact := ⟨rfl⟩
  let dk := Measure.haar (G := s.realCompact)
  have := Analysis.SectionTen.InductionStep.compact_right dk
  have := Analysis.Positive.ClassicalRoots.inversion dk
  let N := M.restrictedDual hs
  let A := N.restrictedDual hs
  let T := HarishChandra.orbit A.onCompact f
  have : FiniteDimensional ℂ T := A.finite_orbits f
  let τ := restrictAction A.onCompact T (orbit_stable A.onCompact f)
  obtain ⟨κ,hκ,hk,he⟩ := type_kernel (W := T) dk τ
  have h (l : M.restricted) :
      f.val l = ∫ k : s.realCompact, κ k * f.val (N.onCompact k⁻¹ l) ∂dk := by
    let D := (Dual.eval ℂ M.restricted l).comp N.restricted.subtype
    let v : T := ⟨f,self_mem_orbit _ _⟩
    exact he (D.comp T.subtype) v (A.reg.weak hc f D)
  have hM : weakContinuous M.onCompact := M.reg.weak hc
  have ht : FiniteTypes M.onCompact := M.reg.real_finiteTypes hs.sheets hm
  obtain ⟨S,hS,H⟩ := finite_orbit_averages (dk := dk) hM M.finite_orbits ht hκ hk
  refine ⟨S,hS,fun l hl ↦ ?_⟩
  have hN : weakContinuous N.onCompact := N.reg.weak hc
  have := N.finite_orbits l
  obtain ⟨y,_,hy⟩ := orbit_average dk hN l hκ
  have hz : y = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨u,hu,_,he'⟩ := H x
    change M.evaluation x y = 0
    rw [hy]
    have e (k : s.realCompact) :
        M.evaluation x (N.onCompact k⁻¹ l) = l.val (M.onCompact k x) := by
      change l.val (M.K (k.val⁻¹)⁻¹ x) = l.val (M.K k.val x)
      rw [inv_inv]
    simp_rw [e]
    exact (he' l.val).symm.trans (hl u hu)
  exact (h l).trans ((hy f.val).symm.trans (by rw [hz,map_zero]))

end BMSZ.AC.HC
