import CombUnipotent.Analysis.IntegralThetaCompact

/-! # Passing compact equivariance through the quotient filtration -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

open MeasureTheory QuotientDual
variable {K D I V X Y : Type*} [Group K] [Group D] [Fintype I]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {i : K →* D} {t : D → X →L[ℂ] X} {r : D → Y →L[ℂ] Y}
  {P : Paths V D I} {F : Layers V X}

namespace Layers
omit [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y] in
theorem Maps.equivariant {G : Layers V Y} {p : X →ₗ[ℂ] Y} (m : Maps F G p)
    (hF : Good P i t F) (hG : Good P i r G) (e : ∀ k x, p (t (i k) x) = r (i k) (p x))
    (k : K) (x : F.Gr) :
    m.induced (hF.compact k x) = hG.compact k (m.induced x) := by
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  apply congrArg G.lower.mkQ
  exact Subtype.ext <| funext fun n ↦ e k (z.val n)

variable (h : Good P i t F)
variable [TopologicalSpace K] [MeasurableSpace K] [IsTopologicalGroup K] [BorelSpace K]
  [CompactSpace K] {dk : Measure K} [IsFiniteMeasure dk] [dk.IsMulRightInvariant]
  [dk.IsOpenPosMeasure] [dk.IsInvInvariant] [SeparatingDual ℂ X] [SeparatingDual ℂ Y]

theorem Good.equivariant_image
    (hs : ∀ x, Continuous fun k ↦ t (i k)⁻¹ x)
    (ha : Accepts dk (fun k ↦ (i k)⁻¹) t {κ | Continuous κ})
    (q : X →L[ℂ] Y) (hq : Function.Surjective q)
    (he : ∀ g x, q (t g x) = r g (q x)) :
    ∃ (G : Layers V Y) (hG : Good P i r G) (p : F.Gr →ₗ[Poly V] G.Gr),
      Function.Surjective p ∧ ∀ k x, p (h.compact k x) = hG.compact k (p x) := by
  obtain ⟨B,hb,hg⟩ := h.explicit_image hs ha q hq he
  exact ⟨_,hg,_,F.onto_image _ _ hb,(F.maps _ _ hb).equivariant h hg (fun k ↦ he (i k))⟩

end Layers

end BMSZ.Analysis.SectionTen.Moment
