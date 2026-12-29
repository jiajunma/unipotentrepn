import CombUnipotent.Analysis.NativeTwistLength
import CombUnipotent.Analysis.StarCompactTwist

/-! # Twisting a smooth contragredient pair in JAMS 7.11 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Symplectic OpenCell Moment QuotientDual HarishChandra

variable {A : ClassicalGroup} {d : A.CoverData}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  (γ : UnitaryCharacter A.G)

theorem SmoothModerate.twist (a : SmoothModerate A π) : SmoothModerate A (γ.twist π) := by
  refine ⟨a.poly,a.separated,a.count,a.complete,γ.strong π a.strong,?_,?_⟩
  · intro p hp x L
    change ContDiff ℝ _ (fun t ↦ L (γ.val (p t) • π (p t) x))
    simp only [map_smul,smul_eq_mul]
    exact (γ.smooth p hp).mul (a.smooth p hp x L)
  intro p hp
  obtain ⟨n,q,hq,hb⟩ := a.growth p hp
  refine ⟨n,q,hq,fun g x ↦ ?_⟩
  change p (γ.val g • π g x) ≤ _
  rw [map_smul_eq_mul,γ.unit,one_mul]
  exact hb g x

theorem CasselmanWallach.twist (a : CasselmanWallach d π) :
    CasselmanWallach d (γ.twist π) := by
  have hp (j) : Compact.Direction ((A.native.paths d.finite).line j) :=
    let h := (A.native.axes d.finite).axis j
    ⟨h.cont,h.zero,h.add⟩
  obtain ⟨D,hD⟩ := a.length
  exact ⟨a.toSmoothModerate.twist γ,_,hD.twist γ hp⟩

/-- Keep the original bilinear form and use the inverse character on
the specified smooth dual. -/
theorem Contragredient.twist (b : Contragredient d π σ J) :
    Contragredient d (γ.twist π) (γ.inverse.twist σ) J :=
  ⟨b.left.twist γ,b.right.twist γ.inverse,StarExact.weighted_paired γ.val b.pairing⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
