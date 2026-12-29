import CombUnipotent.PaperExamples.CountingPairs
import CombUnipotent.Continuation.ClassicalCount

/-! # The representation count in Counting 2.28 from the hypotheses of 2.27 -/

namespace BMSZ.PaperExamples
open DualPart
open Orbit (DualOrbit)
open Counting Counting.JInduction Counting.Continuation Counting.Symbols

theorem sp4_dual : DualOrbit C2 (root .C) := by
  refine ⟨inputs.2.2.sorted,inputs.2.2.positive,by decide,fun k hk ↦ ?_⟩
  have hn : k ∉ C2 := by
    simp [C2]
    change k % 2 = 0 at hk
    omega
  rw [List.count_eq_zero_of_not_mem hn]

variable {G H L : Type} [Group G] [Group H] [Finite G] [Finite H] [Fintype L]
  {S : Resolution G L} {A : L → Prop} {φ : H →* G} {i : Branch}
  (T : Catalogue (xs := C2) (s := .C) S φ sp4_dual i)
  {C V X B U W : Type} [Fintype C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ X]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
  (D : Cut S A C ρ τ) (e : Evaluation (τ.comp φ) B U W)

include D e

/-- The cutoff, Cartan comparison, evaluation and compatibility are exactly those of
the general count. No equality involving the size of the packet is supplied. -/
theorem sp4_packet (ht : T.Cutoff A) (hc : T.CartanAt ρ (2,2)) (hd : D.Compatible) :
    Nat.card U = 8 := by
  let := Fintype.ofFinite (DirectSupport (xs := C2) (s := .C) sp4_dual i)
  rw [T.exact_2_27 D e ht hc inputs.2.2 hd,sp4Count.2.1,sp4Count.1]

end BMSZ.PaperExamples
