import CombUnipotent.Theory.GeneralLinearDeckSections
import CombUnipotent.Theory.ReductionLevi

/-! # The metaplectic section model in the uniform reduction to good parity -/

noncomputable section

namespace BMSZ.Theory.MetaplecticLevi
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate
open Analysis.SectionTen.InductionStep Analysis.Symplectic.Two UnitaryLift
open GoodUnitary (Slots)

variable {T : Tower} {C : Charts T} {S : Stage} {z : Signs}
  {u : Position C S .M z} {d : S.toClassicalGroup.CoverData}
  {L : A.Linear} {F : GLUnitary.Family L} {hr : L.quaternionic = false}
  {x : L.model.U} {y : C.Unip S.rows .M z}
  {G : Type} [Group G] [TopologicalSpace G] {Z : Action G}

/-- The quotient Levi model supplies the metaplectic branch of the
normalized induction hypothesis in the mixed packet theorem. -/
theorem Model.fromLevi (P : Model u d F hr x y Z) :
    FromLevi .M F x (T.rep .M z y.val) Z := by
  rw [FromLevi,ite_eq_left rfl]
  exact ⟨hr,P.normalized⟩

/-- Match the residual rows of the counting problem with the fixed stage.
The class label itself stays unchanged under the identification. -/
theorem fromModels {xs : DualPart} (h : S.rows = xs)
    (Y : L.model.U × C.Unip xs .M z → Action G)
    (p : ∀ a, Nonempty (Model u d F hr a.1
      ⟨a.2.val,by rw [h]; exact a.2.property⟩ (Y a))) :
    ∀ a, FromLevi .M F a.1 (T.rep .M z a.2.val) (Y a) :=
  fun a ↦ (p a).some.fromLevi

end BMSZ.Theory.MetaplecticLevi
