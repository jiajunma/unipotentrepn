import CombUnipotent.Theory.GoodOscillatorAdjoint

/-! # Linearity and conjugation of the weak infinitesimal operators -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open NormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : ClassicalGroup} (a : S.CoverData)
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
    {π : S.G →* (E →L[ℂ] E)}

structure WeakAction (π : S.G →* (E →L[ℂ] E)) : Prop where
  orbit : ∀ u, Continuous (fun g ↦ π g u)
  along : ∀ d : ℝ → S.G, Direction d → ∃ Z : E →L[ℂ] E,
    ∀ u (L : E →L[ℂ] ℂ), HasDerivAt (fun t ↦ L (π (d t) u)) (L (Z u)) 0

namespace WeakAction

variable (h : WeakAction π)

def operator (X : tangentSpace S) : E →L[ℂ] E :=
  (h.along (motion a X) (direction a X)).choose

theorem operator_test (X : tangentSpace S) (u : E) (L : E →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (π (motion a X t) u)) (L (operator a h X u)) 0 :=
  (h.along (motion a X) (direction a X)).choose_spec u L

include h in
theorem coefficient (u : E) (L : E →L[ℂ] ℂ) :
    Extension.order {d | Direction d} (fun g ↦ L (π g u)) 1 := by
  refine ⟨L.continuous.comp (h.orbit u),fun d hd ↦ ?_⟩
  obtain ⟨Z,hZ⟩ := h.along d hd
  refine ⟨fun g ↦ L (π g (Z u)),L.continuous.comp (h.orbit _),fun k ↦ ?_⟩
  simp only [map_mul]
  exact hZ _ (L.comp (π k))

theorem matrix_coefficient (u : E) (L : E →L[ℂ] ℂ) :
    ∃ F : Mat S.V →L[ℝ] ℂ, ∀ X : tangentSpace S, L (operator a h X u) = F X.val := by
  obtain ⟨F,hF⟩ := native_tangents a _ (h.coefficient u L)
  exact ⟨F,fun X ↦ (operator_test a h X u L).unique
    (hF _ (direction a X).zero (direction a X).cont.continuousAt _ (velocity a X))⟩

theorem along_test (u : E) (L : E →L[ℂ] ℂ) {d : ℝ → S.G}
    (hd : Direction d) {X : tangentSpace S} (hx : HasDerivAt (S.native.represent ∘ d) X.val 0) :
    HasDerivAt (fun t ↦ L (π (d t) u)) (L (operator a h X u)) 0 := by
  obtain ⟨F,hF⟩ := native_tangents a _ (h.coefficient u L)
  rw [(operator_test a h X u L).unique
    (hF _ (direction a X).zero (direction a X).cont.continuousAt _ (velocity a X))]
  exact hF d hd.zero hd.cont.continuousAt _ hx

variable [PolynormableSpace ℂ E] [SeparatingDual ℂ E]

omit [PolynormableSpace ℂ E] in
theorem conjugate (g : S.G) (X : tangentSpace S) (u : E) :
    operator a h (adjointMotion a g X) (π g u) = π g (operator a h X u) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he := along_test a h (π g u) L (conjugate_direction g (direction a X))
    (X := adjointMotion a g X) (conjugate_velocity a g X)
  have hm (t : ℝ) : π (g * motion a X t * g⁻¹) (π g u) = π g (π (motion a X t) u) := by
    change (π _ * π g) u = (π g * π (motion a X t)) u
    rw [← map_mul,← map_mul,inv_mul_cancel_right]
  simp only [hm] at he
  exact he.unique (operator_test a h X u (L.comp (π g)))

def differential : tangentSpace S →ₗ[ℝ] (E →L[ℂ] E) where
  toFun := operator a h
  map_add' X Y := by
    apply ContinuousLinearMap.ext
    intro u
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    obtain ⟨F,hF⟩ := matrix_coefficient a h u L
    change _ = L (operator a h X u + operator a h Y u)
    rw [map_add,hF,hF,hF,Submodule.coe_add,map_add]
  map_smul' r X := by
    apply ContinuousLinearMap.ext
    intro u
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    obtain ⟨F,hF⟩ := matrix_coefficient a h u L
    change _ = L (r • operator a h X u)
    rw [← IsScalarTower.algebraMap_smul ℂ r (operator a h X u),map_smul,hF,hF,Submodule.coe_smul_of_tower,map_smul,
      IsScalarTower.algebraMap_smul]

end WeakAction

end BMSZ.Theory.GoodOscillator
