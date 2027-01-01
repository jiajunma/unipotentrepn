import CombUnipotent.Annihilator.SeriesRayData
import CombUnipotent.Annihilator.SeriesRayPlacement
import CombUnipotent.Annihilator.SeriesRayMarks

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Filter Topology
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {β : Type} [Fintype β]
open scoped BigOperators
set_option maxHeartbeats 1200000
variable {n : ℕ}

/-- The signed position keeps both the repeated copy and its position. -/
theorem ray_inclusion_injective (m l : Fin n → ℕ) :
    Function.Injective (rayInclusion m l) := by
  rintro ⟨k, c, j⟩ ⟨k', c', j'⟩ h
  change (⟨Sum.inl ⟨k, c⟩, j⟩ : raySlots (raySize m l)) =
    ⟨Sum.inl ⟨k', c'⟩, j'⟩ at h
  have h₁ : (Sum.inl ⟨k, c⟩ : rayLabels m l) =
      Sum.inl ⟨k', c'⟩ := congrArg Sigma.fst h
  have h₂ : (⟨k, c⟩ : Σ k : Fin n, Fin (m k)) = ⟨k', c'⟩ :=
    Sum.inl.inj h₁
  have hk : k = k' := congrArg Sigma.fst h₂
  subst k'
  have hc : c = c' := eq_of_heq (Sigma.mk.inj h₂).2
  subst c'
  have hj : j = j' := eq_of_heq (Sigma.mk.inj h).2
  subst j'
  rfl

end BMSZ.Counting.Continuation.AV.Packet
