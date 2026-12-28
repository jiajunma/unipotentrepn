import CombUnipotent.Theory.GoodIntegralCompactGraph

/-! # Realizing every smooth scalar section by its invariant derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

namespace CompactJet

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {D : Set (ℝ → K)} {P : Subgroup K} {χ : P →* ℂ}

def jet (D : Set (ℝ → K)) (f : K → ℂ) : List ↥D → K → ℂ
  | [] => f
  | δ₀ :: w => fun a ↦ deriv (fun t ↦ jet D f w (a*δ₀.val t)) 0

omit [IsTopologicalGroup K] in
theorem jet_order {f : C(K,ℂ)} (h : f ∈ Extension.smooth D)
    (w : List ↥D) (n : ℕ) : Extension.order D (jet D f w) n := by
  induction w generalizing n with
  | nil => exact h n
  | cons d w ih =>
    obtain ⟨g,hg,hg'⟩ := (ih (n+1)).2 d.val d.prop
    have e : jet D f (d::w) = g := funext fun a ↦ (hg' a).deriv
    rwa [e]

omit [IsTopologicalGroup K] in
theorem jet_derivative {f : C(K,ℂ)} (h : f ∈ Extension.smooth D)
    (w : List ↥D) (d : D) (a : K) :
    HasDerivAt (fun t ↦ jet D f w (a*d.val t)) (jet D f (d::w) a) 0 := by
  obtain ⟨g,_,he⟩ := (jet_order h w 1).2 d.val d.prop
  exact (he a).differentiableAt.hasDerivAt

omit [IsTopologicalGroup K] in
theorem full (hd : Detects D) :
    FullScalar (U := ↥(graph D P χ)) (read D P χ) P χ (Extension.smooth {d | Direction d}) := by
  intro f
  rw [← hd.2.2]
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨order z [],z.prop.1⟩
  · rintro ⟨hf,hp⟩
    let z : List ↥D → C(K,ℂ) := fun w ↦ ⟨jet D f w,jet_order hf w 0⟩
    have hz : z ∈ graph D P χ := ⟨hp,jet_derivative hf⟩
    exact ⟨⟨z,hz⟩,rfl⟩

end CompactJet

end Directional

end BMSZ.Theory.GoodIntegral
