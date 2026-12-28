import CombUnipotent.Theory.MixedParameterPlaneStabilizer

/-! # The actual parabolic on the catalog group is closed and has compact quotient -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Topology MeasureTheory
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {S : Stage}
  (u : Position C S s z) {P : Submodule ℂ S.V}

theorem groupQ_closed (P : Submodule ℂ S.V) : IsClosed (groupQ u P : Set (Domain u)) := by
  let E := NativeCoordinates.standard S.toClassicalGroup
  let M := NativeCoordinates.coordinates E.e
  exact (Plane.closed M P).preimage (chart_embedding u).continuous

theorem groupQ_cover (hp : Isotropic S.space P) (g : Domain u) :
    ∃ a : groupQ u P, ∃ k : compactGroup u, a.val*k.val = g := by
  let E := NativeCoordinates.standard S.toClassicalGroup
  let M := NativeCoordinates.coordinates E.e
  let x := (chart u).symm g
  obtain ⟨k,hk⟩ := Plane.factor M E.metric hp x
  have hq : chart u (x*k.val) ∈ groupQ u P := by
    change ∀ y, (S.native.defining.data.rep ((chart u).symm (chart u (x*k.val)))).val y ∈ P ↔ y ∈ P
    rw [MulEquiv.symm_apply_apply]
    exact hk
  refine ⟨⟨_,hq⟩,⟨chart u k.val⁻¹,⟨_,S.native.K.inv_mem k.prop,rfl⟩⟩,?_⟩
  change chart u (x*k.val) * chart u k.val⁻¹ = g
  rw [← map_mul,mul_inv_cancel_right]
  exact (chart u).apply_symm_apply g

end Flag
end BMSZ.Theory.MixedParameter
