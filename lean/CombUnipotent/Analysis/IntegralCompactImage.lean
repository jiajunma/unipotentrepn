import CombUnipotent.Analysis.IntegralCompactKernel
import CombUnipotent.Analysis.IntegralPolarReynolds

/-! # Real coordinates of the maximal compact and their polynomial conjugates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}

def coords (s : PolarOrbit.Cover G Q) (ρ : K →* G) (k : K) : Coordinate V → ℂ :=
  Infinitesimal.point (s.rep (ρ k)).toLinearMap

def conjugateCoord (Q : ClassicalSpace V) (i : Coordinate V) : Coordinate V where
  toFun T := conj (i (Q.homJ Q T))
  map_add' T U := by rw [map_add,map_add,map_add]
  map_smul' c T := by
    rw [map_smulₛₗ,map_smul,smul_eq_mul,map_mul,starRingEnd_self_apply,
      RingHom.id_apply,smul_eq_mul]

/-- The compact cover maps onto the real compact form of the complex group. -/
structure RealMatrix [TopologicalSpace K] (s : PolarOrbit.Cover G Q) (ρ : K →* G) : Prop where
  covers : Cycle.Covers s ρ
  real : ∀ k, s.rep (ρ k) ∈ Q.compactGroup
  continuous : Continuous (coords s ρ)
  vacuum : Continuous fun k ↦ s.vacuum (ρ k)

variable [TopologicalSpace K] (c : RealMatrix s ρ)
include c

theorem real_coords (i : Coordinate V) (k : K) :
    coords s ρ k (conjugateCoord Q i) = conj (coords s ρ k i) := by
  have ht : Q.homJ Q (s.rep (ρ k)).toLinearMap = (s.rep (ρ k)).toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := Q.J_surjective x
    rw [Q.homJ_apply_J]
    exact (c.real k).1.2 z
  exact congrArg (fun T ↦ conj (i T)) ht

theorem continuous_scalar {f : G → ℂ} (h : MatrixMap s f) :
    Continuous (fun k ↦ f (ρ k)) := by
  obtain ⟨P,hP,hp⟩ := h
  obtain ⟨p,he⟩ := hP.profile LinearMap.id
  change ∀ z, eval z p = P z at he
  simp only [← hp,← he]
  exact continuous_eval _ c.continuous p

omit c [TopologicalSpace K] in
theorem coords_eq [FiniteDimensional ℂ V] {k l : K} :
    coords s ρ k = coords s ρ l ↔ s.rep (ρ k) = s.rep (ρ l) := by
  refine ⟨fun h ↦ ?_,fun h ↦ by unfold coords; rw [h]⟩
  have e : (s.rep (ρ k)).toLinearMap = (s.rep (ρ l)).toLinearMap :=
    (Module.evalEquiv ℂ (Module.End ℂ V)).injective (LinearMap.ext (fun i ↦ congrFun h i))
  exact LinearEquiv.toLinearMap_injective e

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
