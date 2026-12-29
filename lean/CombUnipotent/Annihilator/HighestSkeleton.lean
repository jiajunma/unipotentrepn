import CombUnipotent.Annihilator.VermaObjects
import CombUnipotent.Annihilator.AllWeights

/-! # The simple skeleton indexed by all normalized weights -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem same_weight {M : Fibre D.U} {ν μ : B.Weight}
    (h : R.IsSimpleQuotient ν M) (k : R.IsSimpleQuotient μ M) : ν = μ := by
  obtain ⟨v,hv,hr,hg⟩ := h.2
  obtain ⟨x,hx,hq,hc⟩ := k.2
  exact R.antisymm_total R.positive_cartan
    (R.weight_le R.lowered (ν := μ) (v := x) (M := M) ⟨hq,hc⟩ (R.highest_weight hr) hv)
    (R.weight_le R.lowered (ν := ν) (v := v) (M := M) ⟨hr,hg⟩ (R.highest_weight hq) hx)

theorem skeleton : ∃ Y : HighestLabels B B.Weight, ∀ ν, R.IsSimpleQuotient ν (Y.obj ν) := by
  choose A h using R.simple_exists
  let Y : HighestLabels B B.Weight := {
    obj := A
    belongs := fun ν ↦ R.simple_belongs (h ν)
    simple := fun ν ↦ (h ν).1
    exhaustive := fun M hM hs ↦ by
      obtain ⟨μ,hμ⟩ := R.highest_quotient hM.2 hs
      exact ⟨μ,R.unique_quotient hμ (h μ)⟩
    distinct := fun ν μ he ↦ R.same_weight (R.transfer_quotient (h ν) (h μ).1 he) (h μ) }
  exact ⟨Y,h⟩

theorem quotient_label {I : Type} (Y : HighestLabels B I) (ν : B.Weight) :
    ∃ i, R.IsSimpleQuotient ν (Y.obj i) := by
  obtain ⟨M,h⟩ := R.simple_exists ν
  obtain ⟨i,hi⟩ := Y.exhaustive M (R.simple_belongs h) h.1
  exact ⟨i,R.transfer_quotient h (Y.simple i) hi⟩

theorem presentations {I : Type} (Y : HighestLabels B I)
    (h : ∀ ν, ∃ l, Series (R.presented ν) Y.obj ⊤ l) : Nonempty (Standards R Y) := by
  choose a ha using R.quotient_label Y
  choose L hL using h
  exact ⟨⟨R.presented,R.vector,R.presented_kernel,R.presented_cyclic,R.presented_belongs,
    L,hL,a,ha⟩⟩

theorem presentations_of_finite {I : Type} {Y : HighestLabels B I} (h : FiniteHighest Y) :
    Nonempty (Standards R Y) :=
  R.presentations Y fun ν ↦ h.1 _ (R.presented_belongs ν)

end Flag.Roots
end BMSZ.Counting.Continuation.AV
