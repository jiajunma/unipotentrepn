import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.NormNum

/-! # Swapped standard pairs generate vectors of sign minus
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Jantzen
open Module
open scoped Classical

variable {k V ι : Type} [Field k] [AddCommGroup V] [Module k V] (b : Basis ι k V) (r : ι → ι) (S : Set ι)

theorem skew_span (T : V →ₗ[k] V) (hT : ∀ i, T (b i) = b (r i)) (hrr : ∀ i, r (r i) = i) (x : V) (hx : x ∈ Submodule.span k (Set.range fun i : S ↦ b i.val - b (r i.val))) :
  T x = -x := by
  have h : Submodule.span k (Set.range fun i : S ↦ b i.val - b (r i.val)) ≤
      LinearMap.ker (T + LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.add_apply, LinearMap.id_apply,
      map_sub, hT, hT, hrr, sub_add_sub_cancel, sub_self]
  have hz := LinearMap.mem_ker.mp (h hx)
  rw [LinearMap.add_apply, LinearMap.id_apply] at hz
  exact eq_neg_of_add_eq_zero_left hz

end BMSZ.Counting.Continuation.AV.Jantzen
