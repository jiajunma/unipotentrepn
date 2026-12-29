import CombUnipotent.Analysis.ThetaScalarPair

/-!
# The simple positive scalar theta lift

The closed joint image may have any scalar source action. A surviving
vacuum forces compatibility on the compact subgroup. No regularity or
multiplicity assertion about other inputs is used.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Module BMSZ.Orbit BMSZ.ClassicalSpace Symplectic Heisenberg
open BMSZ.Analysis.SectionTen.Moment Cycle.Stabilizer.FamilyBounds
open Cycle.Stabilizer PolarOrbit OrbitFibre OrbitFibre.Polarized VacuumCriterion

attribute [local instance] dk_compact dk_count dk_left dk_finite dk_open

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

/-- Both span statements use the actual two compact characters, with
no dimension or stable range constraint. -/
theorem vacuum_spans :
    Spans P.compactSource P.sourceCharacter P.targetOperators (Vacuum.vector P.dim) ∧
    Spans P.compactTarget P.targetCharacter P.sourceOperators (Vacuum.vector P.dim) := by
  let W := S.space.polarization A.space
  let I := Fin (finrank ℂ W)
  let f : (I → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let b := W.subtype.comp f.toLinearMap
  let a := (S.space.bilAdjoint A.space).comp b
  let _ := (pullback a b).toAlgebra
  let _ := (pullback b a).toAlgebra
  have h₁ := SquareRoot.towers a b
  have h₂ := SquareRoot.towers b a
  have hb : LinearMap.range b = W := by
    unfold b
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,Submodule.map_top,
      Submodule.range_subtype]
  have hk : LinearMap.ker b = ⊥ :=
    LinearMap.ker_eq_bot.mpr (W.subtype_injective.comp f.injective)
  obtain ⟨xs,hd,ht⟩ := SmoothTheta.chart_indices (finrank ℂ A.V) (finrank ℂ S.V)
  have c : Polarized S.space A.space xs a b := ⟨P.model.howe,hb,hk,fun _ ↦ rfl,hd,ht,rfl,rfl⟩
  exact P.polarized_spans c (Native.actions c (src S A) (tgt S A))

section Quotient
variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : S.G →* (X →L[ℂ] X)} (q : Model P.dim →L[ℂ] X)
  (hq : Function.Surjective q) (ht : ∀ g w, q (P.targetOperators g w) = π g (q w))
  (hs : ∀ h, ∃ c : ℂ, ∀ w, q (P.sourceOperators h w) = c • q w)

include hq ht hs

theorem vacuum_cyclic (he : q (Vacuum.vector P.dim) ≠ 0) :
    Cyclic π (q (Vacuum.vector P.dim)) :=
  Spans.cyclic q hq ht hs P.vacuum_spans.1 he P.character_action

theorem vacuum_unique :
    VacuumCriterion.Unique (π.comp S.native.K.subtype) P.targetCharacter
      (q (Vacuum.vector P.dim)) :=
  Spans.unique q hq ht hs P.vacuum_spans.2

end Quotient

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
  [PolynormableSpace ℂ X] [T2Space X] [FirstCountableTopology X] [CompleteSpace X]
  {π : S.G →* (X →L[ℂ] X)} {B : Positive.Form X}

/-- Any such positive quotient is irreducible in its original topology. -/
theorem vacuum_irreducible (q : Model P.dim →L[ℂ] X)
    (hq : Function.Surjective q) (ht : ∀ g w, q (P.targetOperators g w) = π g (q w))
    (hs : ∀ h, ∃ c : ℂ, ∀ w, q (P.sourceOperators h w) = c • q w)
    (he : q (Vacuum.vector P.dim) ≠ 0) (hb : Positive.UnitaryForm (fun g ↦ π g) B) :
    Positive.Irreducible (fun g ↦ (π g).toLinearMap) := by
  refine VacuumCriterion.irreducible S.dk P.continuous_targetCharacter ?_ ?_
    (P.vacuum_unique q hq ht hs) (P.vacuum_cyclic q hq ht hs he) hb
  · intro x
    obtain ⟨w,rfl⟩ := hq x
    exact (q.continuous.comp (P.targetStrong w)).congr fun k ↦ ht k.val w
  intro k
  rw [← ht]
  exact (congrArg q (P.target_character_action k)).trans (map_smul q _ _)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
