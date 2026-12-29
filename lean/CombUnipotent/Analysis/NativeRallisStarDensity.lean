import CombUnipotent.Analysis.NativeRallisStarAdjoint

/-! # Density of the scalar adjoint by compact separation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

namespace ScalarAdjoint
variable {R : ClassicalGroup}
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
    {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
    {ψ : u.frame.native.large →* ℂ} {Y Z : Sections R}
    (S : ScalarSection u ψ Y) (T : ScalarSection u (reciprocal ψ) Z)
variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    {σ : R.G →* (X →L[ℂ] X)} {H : Positive.Form X}
    (h : UnitaryForm (fun g ↦ σ g) H)

theorem same_compact (hc : Continuous ψ)
    (hr : ∀ t, u.frame.native.char ψ t = (‖u.frame.native.char ψ t‖ : ℂ)) :
    Set.range S.compact = Set.range T.compact := by
  have h : Extension.restriction R.native.K.subtype (u.frame.native.char ψ) =
      Extension.restriction R.native.K.subtype (u.frame.native.char (reciprocal ψ)) := by
    apply MonoidHom.ext
    intro m
    rw [Directional.compact_reciprocal hc]
    change u.frame.native.char ψ _ = conj (u.frame.native.char ψ _)
    rw [hr,Complex.conj_ofReal]
  ext f
  rw [S.full,T.full,h]

variable [IsTopologicalAddGroup X]
include h

theorem dense (ha : CW.ModuleOf R σ) (hm : CW.Rank R σ)
    (heq : Set.range S.compact = Set.range T.compact)
    (e : X →L[ℂ] Z.X) (hi : Function.Injective e)
    (p : Y.X →L[ℂ] X)
    (hp : ∀ w y, H w (p y) = ∫ a, S.compact y a * conj (T.compact (e w) a) ∂R.dk)
    (hu : ∀ g y, p (Y.τ g y) = σ g (p y)) : DenseRange p := by
  obtain ⟨_,_,_,_⟩ := ha.frechet
  have ht : Accepts R.dk R.native.K.subtype σ {κ | Continuous κ} := by
    let : UniformSpace X := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup X := isUniformAddGroup_of_addCommGroup
    exact accepts_compact ha.compact
  have hs (g) : Set.MapsTo (σ g) (p.range : Set X) p.range := by
    rintro _ ⟨y,rfl⟩
    exact ⟨_,hu g y⟩
  intro x
  by_contra hn
  obtain ⟨w,hw,hx⟩ := InductionStep.separates h p.range.topologicalClosure
    p.range.isClosed_topologicalClosure (fun g _ hw ↦ (hs g).closure (σ g).continuous hw)
    hm ht ha.inverse R.native.separates hn
  obtain ⟨y,hy⟩ := (show T.compact (e w) ∈ Set.range S.compact by
    rw [heq]; exact Set.mem_range_self _)
  have hz : e w = 0 := by
    apply SiegelBarrier.definite T
    change (∫ a, conj (T.compact (e w) a) * T.compact (e w) a ∂R.dk) = 0
    have ht := mem_perpendicular.mp hw (p y) (p.range.le_topologicalClosure ⟨y,rfl⟩)
    rw [← h.hermitian,hp,hy] at ht
    simp only [map_eq_zero] at ht
    simpa only [mul_comm] using ht
  have hw' := hi (hz.trans (map_zero e).symm)
  exact hx (by rw [hw',map_zero]; rfl)

end ScalarAdjoint
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
