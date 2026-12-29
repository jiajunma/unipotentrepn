import CombUnipotent.Analysis.NativeRallisSourceFullTopology
import CombUnipotent.Analysis.OpenCellClosureModel
import CombUnipotent.Analysis.NativeRallisSourceRiesz

/-! # Compact comparison data for every native contragredient pair -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Directional Symplectic
variable {A : ClassicalGroup} {d : A.CoverData}
  {E H : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  [PolynormableSpace ℂ H] [T2Space H] [FirstCountableTopology H] [CompleteSpace H]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)} {B : Pairing E H}

open OpenCell.Closure

theorem small_model (a : Contragredient d π σ B) :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℂ Q)
      (j : E →L[ℂ] Q) (v : H →L⋆[ℂ] Q),
      Small A.dk A.native.K.subtype (⇑σ) (⇑π) B.flip {g | Direction g} {g | Direction g} j v := by
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := E)
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := H)
  obtain ⟨u⟩ := CartanAxes.exists_axes A.space A.sig
  have w := a.left.toSmoothModerate.weakAction
  have z := a.right.toSmoothModerate.weakAction
  obtain ⟨Q,n,i,c,j,hj,hd,h,hT,p,hp,he⟩ := placement a u w
  obtain ⟨v,hv⟩ := riesz_pair hj hd hp he
  have hi := dual_injective hv a.pairing.right
  have hE (x) (hx : normA j x = 0) : x = 0 :=
    hj ((norm_eq_zero.mp (show ‖j x‖ = 0 from hx)).trans (map_zero j).symm)
  have hH (y) (hy : normD v y = 0) : y = 0 :=
    hi ((norm_eq_zero.mp (show ‖v y‖ = 0 from hy)).trans (map_zero v).symm)
  have hg := local_of_exact d h
  have hK : Continuous A.native.K.subtype := continuous_subtypeVal
  refine ⟨Q,n,i,j,v,flip_pair a.pairing,metric_pair hv hd h,?_,?_,
    weak_on a.left.toSmoothModerate,fun _ h ↦ Direction.map _ hK h,
    fun _ h ↦ Direction.inverse (Direction.map _ hK h),
    fun x ↦ (a.left.strong x).comp hK,fun x ↦ (a.left.strong x).comp hK.inv,
    fun x ↦ by rw [map_one,inv_one,map_one]; rfl,a.right.admissible,A.native.separates⟩
  · obtain ⟨K,hK,hb⟩ := hT
    exact compact_topology d u z a.right (dual_controlled hv hd a.pairing h)
      (normD_form v) hH (dual_growth hv hd a.pairing hg)
      ⟨K,hK,dual_casimir hv hd u w z a.pairing hK hb⟩
  exact full_topology hK (compact_topology d u w a.left (h.controlled j.continuous.norm)
    (normA_form j) hE hg hT)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
