import CombUnipotent.Howe.DualLength
import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationQuotient
import CombUnipotent.Theory.WavefrontGermActions

/-!
# Removing the right radical of an invariant pairing

The first representation remains on its given space. The right
representation initially needs only smooth moderate growth and
separation of vectors in the first space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
open Theory Theory.InducedUnitary Theory.WavefrontRow.Incidence
open QuotientDual BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds

variable {A : ClassicalGroup} {d : A.CoverData} {X : Action A.G}
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {ρ : A.G →* (Y →L[ℂ] Y)}

theorem partner_quotient (hx : CasselmanWallach d (operators X))
    (hy : SmoothModerate A ρ) (B : Pairing X.V Y)
    (hc : Continuous fun z : X.V × Y ↦ B z.1 z.2)
    (hs : ∀ x, (∀ y, B x y = 0) → x = 0)
    (he : ∀ g x y, B x (ρ g y) = B (operators X g⁻¹ x) y) :
    ∃ U : Action A.G, ∃ J : Pairing X.V U.V,
      Contragredient d (operators X) (operators U) J := by
  let N := B.flip.ker
  have := hy.poly
  have := hy.count
  let : UniformSpace Y := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y := isUniformAddGroup_of_addCommGroup
  have := hy.complete
  have hN : IsClosed (N : Set Y) := Pairing.closed_kernel
    (A := B.flip) (hc.comp continuous_swap)
  have := polynormable_quotient N
  have := first_quotient N
  have hi (g : A.G) (y : Y) (h : y ∈ N) : ρ g y ∈ N := by
    apply LinearMap.mem_ker.mpr
    ext x
    exact (he g x y).trans (LinearMap.congr_fun (LinearMap.mem_ker.mp h) _)
  let τ := Globalization.quotient ρ N hi
  have ha : SmoothModerate A τ := hy.descend N.mkQL N.isOpenMap_mkQ N.mkQ_surjective
    (fun _ _ ↦ rfl) (QuotientAddGroup.completeSpace_right _ N.toAddSubgroup)
  let U := Germs.action τ
  let J : Pairing X.V (Y ⧸ N) := (Pairing.reduce B).comp B.ker.mkQ
  have hb : QuotientDual.Paired (operators X) τ J := by
    refine ⟨(Pairing.continuous_reduce hc).comp
      ((B.ker.mkQL.continuous.comp continuous_fst).prodMk continuous_snd),?_,?_,?_⟩
    · intro x h
      exact hs x (fun y ↦ h (N.mkQ y))
    · intro v h
      obtain ⟨y,rfl⟩ := N.mkQ_surjective v
      exact (Submodule.Quotient.mk_eq_zero N).mpr (LinearMap.mem_ker.mpr (LinearMap.ext h))
    intro g x v
    obtain ⟨y,rfl⟩ := N.mkQ_surjective v
    exact he g x y
  exact ⟨U,J,opposite_dual (U := U) hx ha hb⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
