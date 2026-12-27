import CombUnipotent.Theory.GoodTowerPaper
import CombUnipotent.Theory.GoodTowerSigns

/-! # Moving the smooth structure to actual representatives -/

noncomputable section

namespace BMSZ.Theory.GoodTower
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate

variable {T : Tower} {S : Stage} {C : Charts T} {s : Kind} {z : Signs}
  {u : Position C S s z} {X : Smooth S} {Y : Action (T.G s z)}

theorem transport_complete (e : X.E ≃L[ℂ] Y.V)
    (h : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _)) :
    @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _) := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  let j : X.E ≃ᵤ Y.V := ⟨e.toLinearEquiv.toEquiv,e.toContinuousLinearMap.uniformContinuous,
    e.symm.toContinuousLinearMap.uniformContinuous⟩
  exact j.completeSpace_iff.mp h

/-- Analytic data on the representations in a chart. The differentiated
action is given on a smooth model, with no choice of differential on
the class representative itself. -/
structure SmoothCategory (A : Atlas T) (C : Charts T) : Prop where
  presentation : ∀ {S : Stage} {s z} (u : Position C S s z), ∀ Y ∈ (A s z).cw,
    ∃ X : Smooth S, @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _) ∧
      ∃ i : Presentation X Y, i.group = u.group
  lines : ∀ {S : Stage} {s z} (u : Position C S s z) (χ : UnitaryCharacter S.G),
    GLUnitary.line (χ.val.comp u.group.symm.toMonoidHom) ∈ (A s z).cw

theorem orbit_continuous (i : Presentation X Y) (e : i.group = u.group) (y : Y.V) :
    Continuous fun g ↦ Y.act (u.group g) y := by
  obtain ⟨x,rfl⟩ := i.e.surjective y
  simp only [← e, ← i.comm]
  exact i.e.continuous.comp (X.strong x)

/-- Differentiate after conjugating the enveloping algebra action.
Testing against the composite functional suffices. -/
theorem differential (i : Presentation X Y) (e : i.group = u.group) :
    Compatible S.dirs (u.pull Y) ((i.e.toLinearEquiv.conjAlgEquiv ℂ).toAlgHom.comp X.d) := by
  intro r y l
  have h := X.compat r (i.e.symm y) (l.comp i.e.toContinuousLinearMap)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    i.comm,e,i.e.apply_symm_apply] at h
  exact h

namespace SmoothCategory
variable {A : Atlas T} (a : SmoothCategory A C)
include a

theorem differentiated (u : Position C S s z) : u.Differentiated := by
  intro r hr
  obtain ⟨V,hV,i,e⟩ := a.presentation u _ ((A s z).member r hr)
  have hi : Topology.IsInducing i.e.symm.toLinearEquiv.toLinearMap :=
    i.e.symm.toHomeomorph.isInducing
  have := hi.polynormableSpace
  have := hi.firstCountableTopology
  exact ⟨⟨transport_complete i.e hV,orbit_continuous i e,_ , differential i e⟩⟩

theorem seed : Lines A C := fun u _ ↦ a.lines u

/-- Applying the negative twist to a single trivial character and
evaluating its orbit at one proves continuity in every chart. -/
theorem continuous_neg (d : Components C A) : d.ContinuousNeg := by
  intro S s z u _
  let χ := (UnitaryCharacter.trivial S.G).val.comp u.group.symm.toMonoidHom
  let V := GLUnitary.line χ
  have hz : V ∈ (A s z).cw := a.lines u (UnitaryCharacter.trivial S.G)
  obtain ⟨X,_,i,e⟩ := a.presentation u _ (d.neg_closed s z V hz)
  have ho : Continuous fun g ↦ d.neg s z (u.group g) * (χ (u.group g) * 1) := by
    exact orbit_continuous i e (1 : ℂ)
  simpa only [show χ = 1 from rfl,MonoidHom.one_apply,one_mul,mul_one] using ho

end SmoothCategory

end BMSZ.Theory.GoodTower
