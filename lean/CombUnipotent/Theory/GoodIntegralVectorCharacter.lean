import CombUnipotent.Theory.GoodIntegralVectorLeft
import CombUnipotent.Theory.GoodIntegralVectorProbe

/-! # Conjugation of the normalized character by the first group -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

open Analysis.OpenCell.Kernel Analysis.Positive
open scoped InnerProductSpace ContDiff
attribute [local instance] dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

namespace VectorGraph

theorem diagonal_character {G H J : Type} [Group G] [Group H] [Group J]
    {ι : G →* H} {a : G →* J} {b : H →* J} {P : Subgroup J} {S : Subgroup H}
    (hd : ∀ g, a g * b (ι g) ∈ P) (hs : ∀ s, b (S.subtype s) ∈ P)
    (hc : ∀ g h, Commute (a g) (b h)) (χ : P →* ℂ) :
    Preserves ι S (fun s ↦ χ ⟨_,hs s⟩) := by
  intro g s t h
  let r : P := ⟨_,hd g⟩
  let y (s : S) : P := ⟨_,hs s⟩
  have e : r * y s = y t * r := by
    apply Subtype.ext
    change a g * b (ι g) * b (S.subtype s) = b (S.subtype t) * (a g * b (ι g))
    rw [mul_assoc,← map_mul b,h,map_mul b,← mul_assoc,(hc g _).eq,mul_assoc]
  have he := congrArg χ e
  rw [map_mul χ,map_mul χ,mul_comm (χ (y t))] at he
  exact mul_left_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit r).map χ)) he

theorem preserved (ψ : u.frame.native.large →* ℂ) :
    Preserves u.frame.embedding u.frame.native.W.small
      (targetScalar (ψ.comp (smallLift u.frame.native.diagonal))) := by
  let p := u.frame.native
  have a := p.splitCoordinates
  have hj := a.middle p.space p.form
  have hY := a.stabilizers p.hflag
  have hor := a.isometry p.space p.form
  have hη : Continuous p.W.small.subtype := continuous_subtypeVal
  let : SecondCountableTopology p.W.small :=
    inferInstanceAs (SecondCountableTopology (p.W.small : Set U.G))
  let dp : Measure p.large := Measure.haar
  let ds : Measure p.W.small := Measure.haar
  have hker := lift_central_kernel (Y := p.Y) p.central
  have : R.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self R.dg]; infer_instance
  have : U.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self U.dg]; infer_instance
  have hm := p.forms.small_modular p.space hor hj p.form p.size R.dk dp R.dg ds U.dg p.diagonal
    a.image u.C₃.cont (u.C₃.finite (F.phase k).large).isCompact continuous_subtypeVal
    (a.components p.space p.form) hY hker F.cont hη p.small_ker p.paper
  have he : targetScalar (ψ.comp (smallLift p.diagonal)) =
      ⇑(p.forms.smallInduce p.space hj p.diagonal ψ) := by
    funext s
    change _ = p.forms.induce p.space hj p.diagonal ψ (smallLift p.diagonal s)
    rw [p.forms.induce_apply p.space hj p.diagonal p.paper,targetScalar,hm]
    rfl
  rw [he]
  exact diagonal_character p.diagonal.diagonal p.diagonal.small p.diagonal.commute
    (p.forms.induce p.space hj p.diagonal ψ)

theorem preserved_dual (ψ : u.frame.native.large →* ℂ) :
    Preserves u.frame.embedding u.frame.native.W.small
      (targetScalar (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹)) := by
  have h := preserved u (reciprocal ψ)
  have he : ⇑((reciprocal ψ).comp (smallLift u.frame.native.diagonal)) =
      (fun x ↦ ((ψ.comp (smallLift u.frame.native.diagonal)) x)⁻¹) :=
    funext fun _ ↦ reciprocal_apply _ _
  rwa [he] at h

end VectorGraph
end Directional

end BMSZ.Theory.GoodIntegral
