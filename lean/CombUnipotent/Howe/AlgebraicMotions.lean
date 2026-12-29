import CombUnipotent.Howe.WeakPolynomial
import CombUnipotent.Howe.HomAction

/-!
# Comparison of the two algebraic compact actions with the phase model

Inversion of the defining matrix is part of pullback on polynomial
functions. Surjectivity on each compact matrix group includes every
component and does not require a choice of section.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

open Orbits Howe
attribute [local instance] testTopology testAdd
variable (Z : Model s t α β b)

theorem source_motion [TopologicalSpace s.realCompact] [IsTopologicalGroup s.realCompact]
    (hs : ClassicalCover s) (hc : CompactCoordinates s) :
    Nonempty (CompactMotion β LinearMap.id (Q.postHowe W) (weakAction Z.sourceReal)) := by
  let κ := fun k : s.realCompact ↦
    (howeAction ((1 : W ≃ₗ[ℂ] W),(s.rep k.val)⁻¹)).toLinearMap
  refine compact_motion (π := Z.sourceReal) ((Z.source_rational hs).local_action hc)
    (s.vacuum.comp s.realCompact.subtype) hc.vacuum κ ?_ ?_
  · apply Set.Subset.antisymm
    · rintro _ ⟨k,rfl⟩
      exact ⟨⟨_,Q.compactGroup.inv_mem k.prop⟩,rfl⟩
    rintro _ ⟨g,rfl⟩
    obtain ⟨k,hk⟩ := s.compact_surjective g⁻¹
    have he : s.rep k.val = g.val⁻¹ := congrArg Subtype.val hk
    exact ⟨k,by dsimp only [κ]; rw [he,inv_inv]⟩
  intro k
  obtain ⟨q,hq,he⟩ := Z.actions.source k.val
  exact ⟨q,fun z ↦ by rw [hq,map_inv]; rfl,he⟩

theorem target_motion [TopologicalSpace t.realCompact] [IsTopologicalGroup t.realCompact]
    (ht : ClassicalCover t) (hc : CompactCoordinates t) :
    Nonempty (CompactMotion β LinearMap.id (P.preHowe V) (weakAction Z.targetReal)) := by
  let κ := fun k : t.realCompact ↦
    (howeAction ((t.rep k.val)⁻¹,(1 : V ≃ₗ[ℂ] V))).toLinearMap
  refine compact_motion (π := Z.targetReal) ((Z.polynomial_rational ht).local_action hc)
    (t.vacuum.comp t.realCompact.subtype) hc.vacuum κ ?_ ?_
  · apply Set.Subset.antisymm
    · rintro _ ⟨k,rfl⟩
      exact ⟨⟨_,P.compactGroup.inv_mem k.prop⟩,rfl⟩
    rintro _ ⟨g,rfl⟩
    obtain ⟨k,hk⟩ := t.compact_surjective g⁻¹
    have he : t.rep k.val = g.val⁻¹ := congrArg Subtype.val hk
    exact ⟨k,by dsimp only [κ]; rw [he,inv_inv]⟩
  intro k
  obtain ⟨q,hq,he⟩ := Z.actions.target k.val
  exact ⟨q,fun z ↦ by rw [hq,map_inv]; rfl,he⟩

end BMSZ.AC.Model
