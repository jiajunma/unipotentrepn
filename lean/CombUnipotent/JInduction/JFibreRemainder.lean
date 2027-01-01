import CombUnipotent.Annihilator.Powers
import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- The kernel is exactly the set of residual classes. -/
theorem supported_projection_kernel (D : Submodule ℂ A) (M : A →ₗ[ℂ] A) (hm : ∀ a, M (M a) = M a) (Q : (A ⧸ D) →ₗ[ℂ] (A ⧸ D)) (hq : ∀ a, Q (D.mkQ a) = D.mkQ (M a))  : (LinearMap.ker Q : Set (A ⧸ D)) = Set.range (fun a => D.mkQ (a - M a)) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := D.mkQ_surjective x
    have hxQ : Q (D.mkQ a) = 0 := LinearMap.mem_ker.mp hx
    have hMa : D.mkQ (M a) = 0 := by
      calc
        D.mkQ (M a) = Q (D.mkQ a) := (hq a).symm
        _ = 0 := hxQ
    refine ⟨a, ?_⟩
    calc
      D.mkQ (a - M a) = D.mkQ a - D.mkQ (M a) :=
        map_sub D.mkQ a (M a)
      _ = D.mkQ a - 0 := by rw [hMa]
      _ = D.mkQ a := sub_zero _
  · rintro ⟨a, rfl⟩
    apply LinearMap.mem_ker.mpr
    have hM : M (a - M a) = 0 := by
      calc
        M (a - M a) = M a - M (M a) := map_sub M a (M a)
        _ = M a - M a := by rw [hm a]
        _ = 0 := sub_self (M a)
    calc
      Q (D.mkQ (a - M a)) = D.mkQ (M (a - M a)) := hq (a - M a)
      _ = D.mkQ 0 := by rw [hM]
      _ = 0 := map_zero D.mkQ

end BMSZ.Counting.JInduction
