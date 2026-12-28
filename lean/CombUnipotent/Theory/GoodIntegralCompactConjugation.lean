import CombUnipotent.Theory.GoodIntegralConjugate

/-! # The full scalar compact realization of the conjugate -/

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
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] {P : Subgroup K}
  {a b : P → ℂ} {Z : Set (ℝ → K)}

def conjugateMap (i : L.X →L[ℂ] C(K,ℂ)) : (opposite L).X →L[ℂ] C(K,ℂ) :=
  (starL ℂ).toContinuousLinearMap.comp (i.comp (Bar.ofBar (E := L.X)))

theorem conjugate_full {i : L.X →L[ℂ] C(K,ℂ)}
    (h : FullScalar i P a (Extension.smooth Z))
    (e : ∀ p, b p = conj (a p)) :
    FullScalar (conjugateMap i) P b (Extension.smooth Z) := by
  intro f
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨hx,he⟩ := (h (i x)).mp (Set.mem_range_self x)
    refine ⟨Extension.conjugate_set _ hx,fun p k ↦ ?_⟩
    change conj (i x (p.val*k)) = b p * conj (i x k)
    rw [he,map_mul,e]
  · rintro ⟨hf,he⟩
    have a : star f ∈ Set.range i := by
      refine (h _).mpr ⟨Extension.conjugate_set _ hf,fun p k ↦ ?_⟩
      change conj (f (p.val*k)) = _ * conj (f k)
      rw [he,e,map_mul,starRingEnd_self_apply]
    obtain ⟨x,hx⟩ := a
    exact ⟨Bar.toBar x,(congrArg star hx).trans (star_star _)⟩

end Directional

end BMSZ.Theory.GoodIntegral
