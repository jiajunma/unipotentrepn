import CombUnipotent.Theory.JAMSLinearParameter
import CombUnipotent.Theory.JAMSLinearIndependence

/-! # The central character on the original real, quaternionic and both unitary actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Orbit BMSZ.Theory BMSZ.Counting.ComplexGroups

theorem real_central_character {n : ℕ} {xs : DualPart} {X : Action (RealGL n)} (h : SpecialA
    realMatrix xs X) :
    ∃ d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V, TypeACW realMatrix X d ∧ Differentiates
      realMatrix X d ∧ Killed (linearValues xs) d ∧ ∀ (z : Subalgebra.center ℂ (Family.linear.U
      n)) (v : X.V), d z.val v = linearChar n (linearValues xs) z • v := by
  obtain ⟨hv, hX, d, hc, hd, hk⟩ := h
  refine ⟨d, hc, hd, hk, ?_⟩
  intro z v
  exact linear_killed_central (linearValues_valid hv) hk z v

theorem quaternion_central_character {n : ℕ} {xs : DualPart} {X : Action (QuaternionGL n)} (h :
    SpecialA quaternionMatrix xs X) :
    ∃ d : Family.linear.U (n+n) →ₐ[ℂ] Module.End ℂ X.V, TypeACW quaternionMatrix X d ∧
      Differentiates quaternionMatrix X d ∧ Killed (linearValues xs) d ∧ ∀ (z :
      Subalgebra.center ℂ (Family.linear.U (n+n))) (v : X.V), d z.val v = linearChar (n+n)
      (linearValues xs) z • v := by
  rcases h with ⟨hv, hs, d, hc, hd, hk⟩
  exact ⟨d, hc, hd, hk, fun z v => linear_killed_central (linearValues_valid hv) hk z v⟩

theorem unitary_central_character {cv : Bool} {s : Signs} {xs : DualPart} {X : Action (Unitary cv
    s)} (h : SpecialUnitary cv s xs X) :
    ∃ d : Family.linear.U (s.1+s.2) →ₐ[ℂ] Module.End ℂ X.V, TypeACW (unitaryMatrix (cv := cv) (z
      := s)) X d ∧ Differentiates (unitaryMatrix (cv := cv) (z := s)) X d ∧ Killed (linearValues
      xs) d ∧ ∀ (z : Subalgebra.center ℂ (Family.linear.U (s.1+s.2))) (v : X.V), d z.val v =
      linearChar (s.1+s.2) (linearValues xs) z • v := by
  rcases h.1 with ⟨hv, hs, d, hc, hd, hk⟩
  exact ⟨d, hc, hd, hk, fun z v =>
    linear_killed_central (linearValues_valid hv) hk z v⟩

theorem partition_kernel_description {n : ℕ} {xs : DualPart} (h : Valid .A n xs) (u :
    Family.linear.U n) :
    u ∈ Family.linear.kernel n (linearValues xs) ↔ ∃ z : Subalgebra.center ℂ (Family.linear.U
      n), z.val = u ∧ linearChar n (linearValues xs) z = 0 := by exact linear_kernel_iff (linearValues_valid h) u

end BMSZ.Theory.Paper.JAMS.Family
