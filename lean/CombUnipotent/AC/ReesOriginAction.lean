import CombUnipotent.AC.ReesKilledCommon
import CombUnipotent.AC.ReesStableTop

/-! # Finiteness of the ordinary parameter quotient over the specialized operator algebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M]
    (σ : A →+* R) (p q : End A M)

/-- The ordinary quotient precedes removal of any torsion. -/
theorem killed_origin (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)
    (hk : ∀ z : A, σ z = 0 → ∃ c d : A, z = c * a + d * b) :
    killed σ (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) := by
  have h := origin_relation σ p q (kernel_of_parameters σ p q a b ha hb hk)
  intro z hz
  change ∀ x : M ⧸ (p.range ⊔ q.range), z • x = 0
  intro x
  obtain ⟨y,rfl⟩ := (p.range ⊔ q.range).mkQ_surjective x
  rw [← map_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (h z hz y)

theorem finite_at_zero (hs : Function.Surjective σ) (X : ModuleCat.{0} A)
    (hx : killed σ X) [Module.Finite A X] : Module.Finite R (atZero σ hs X hx) := by
  letI := actionAtZero σ hs hx
  change Module.Finite R X
  obtain ⟨T,ht⟩ := Module.Finite.fg_top (R := A) (M := X)
  refine ⟨T,stable_top _ ?_ T ht (fun x h ↦ Submodule.subset_span h)⟩
  intro a x hx'
  rw [← smul_zero_action σ hs hx a x]
  exact Submodule.smul_mem _ _ hx'

end BMSZ.AC.Rees
