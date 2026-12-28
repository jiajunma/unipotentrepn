import CombUnipotent.Theory.GoodIntegralJetAgreement

/-! # Smooth scalarizations on arbitrary matrix charts of the target -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical ContDiff

namespace Directional.Profile



variable {H Λ : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace Λ] {a : Λ → H → ℂ}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {u : V → H}

omit [IsTopologicalGroup H] [FiniteDimensional ℝ V] in
theorem compact_word (hu : Extension.Product {d | Direction d} u) :
    Schwartz.Word (fun z ↦ fun _ : Unit ↦ u z) := by
  induction hu with
  | unit => exact .compact _ continuous_const
  | step _ hd _ c ih => exact ih.mul (.line _ hd c)

omit [IsTopologicalGroup H] in
theorem Regular.shifted (h : Regular a) (l : Λ)
    (hu : Extension.Product {d | Direction d} u) (y : H) :
    ContDiff ℝ ∞ (fun z ↦ a l (y * u z)) := by
  obtain ⟨v,hv,he⟩ := h V Unit _
    ((Schwartz.Word.compact (fun _ ↦ y) continuous_const).mul (compact_word hu))
  have hh := (Schwartz.point l ()).contDiff.comp hv
  have hh' : ⇑(Schwartz.point l ()) ∘ v = (fun z ↦ a l (y * u z)) :=
    funext fun z ↦ he z l ()
  rwa [hh'] at hh

variable {B : Type} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
  {T : H →* B} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem Regular.matrix (h : Regular a) (l : Λ)
    (hu : Extension.Product {d | Direction d} u)
    (c : Extension.MatrixFrame T u) (hc : Continuous T) {x : X → H}
    (hx : Continuous x) (hd : ContDiff ℝ ∞ (T ∘ x)) :
    ContDiff ℝ ∞ (fun z ↦ a l (x z)) := by
  have := FiniteDimensional.completeSpace ℝ V
  obtain ⟨v,_,hv,he⟩ := c.retract hc hu.continuous hu.zero (word_regular hc hu)
  exact Extension.ordinary_in_matrix hv he (h.shifted l hu) hx hd

end Directional.Profile

end BMSZ.Theory.GoodIntegral
