import CombUnipotent.Analysis.SymplecticCompact

/-! # Restricting the ambient oscillator representation to the compact cover -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
open Heisenberg

/-- A compact group mapping onto the compact group of a classical space,
with a strongly continuous action implementing that map. -/
structure Cover (F : Adapted C l) (K : Type*) [Group K] [TopologicalSpace K] where
  rep : K →* C.realGroup
  compact : ∀ k, (rep k).val ∈ C.compactGroup
  onto : ∀ p : C.realGroup, p.val ∈ C.compactGroup → ∃ k, rep k = p
  action : Oscillator K l
  implements : ∀ k x z, (action.atPoint k).sym (point x z) =
    point (F.act (rep k) x) z

namespace Cover
variable {F : Adapted C l} {K : Type*} [Group K] [TopologicalSpace K] (D : Cover F K)

def unitary (k : K) := F.rotation _ (D.compact k)

theorem onto_rotation (hd : C.d = -1) (U : Phase l ≃ₗᵢ[ℝ] Phase l)
    (h : ∀ x, U (turn l x) = turn l (U x)) : ∃ k, D.unitary k = U := by
  have hk := F.lift_compact U h hd
  obtain ⟨k,e⟩ := D.onto ⟨F.lift U,hk.1⟩ hk
  refine ⟨k,?_⟩
  apply LinearIsometryEquiv.ext
  intro x
  change F.act (D.rep k) x = U x
  apply F.injective
  rw [F.act_vec,e]
  exact F.lift_vec U x

def rotations [CompactSpace K] (hd : C.d = -1) :
    Rotations K l where
  rot := D.action.atPoint
  continuous := joint (fun k ↦ (D.action.atPoint k).op.toContinuousLinearMap) D.action.strong
  U := D.unitary
  comm := fun k ↦ F.commutes _ (D.compact k)
  onto := D.onto_rotation hd
  acts := D.implements

end Cover
end BMSZ.Analysis.Symplectic
