import CombUnipotent.JInduction.JRowNormalized
import CombUnipotent.JInduction.JRowProduct
import CombUnipotent.JInduction.JRowActProduct
import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The lifted column acts on the entire ambient space. -/
theorem row_lift_ambient [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (c : MonoidAlgebra ℂ G) (p : Z →ₗ[ℂ] ℂ) (m : V →ₗ[ℂ] ℂ) (v : Z) (w : Z) (hv : v ≠ 0) (hc : S.asAlgebraHom c = p.smulRight v) (hm : ∀ z : V, P.asAlgebraHom c z = m z • i v) (z : V) : P.asAlgebraHom (rowLift S p w) z = m z • i w := by
  obtain ⟨l, hl⟩ := dual_row_normalization v hv
  rw [← row_lift_product S c p l v w hl hc]
  exact column_product_on_ambient S hS P i c m l v w hl hm z

end BMSZ.Counting.JInduction
