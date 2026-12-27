import CombUnipotent.Cartans.RealMatrixBSign
import CombUnipotent.Cartans.RealMatrixBMarkedLines

/-! # Conjugacy of the whole type B family under SO on the prescribed space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

variable {e : B ⊕ G ≃ Axis t s r A} {o : Axis t s r A ≃ Fin n}

variable {x y : Marked C pos e o} {f : V ≃ₗ[ℂ] V}

theorem matrix_of_actual (hf : x.relatedBy y f) :
    related (if pos then 1 else -1) x.param y.param := by
  obtain ⟨g,hg,hd⟩ := adjust_through hf
  exact ⟨_,(so_iff pos _).mp ⟨hd,through_real x.place y.place hg.1.real⟩,
    through_normalizes x.place y.place hg.1,from_lines hg.2.1,
    (x.character_test y g).mp hg.2.2⟩

theorem actual_of_matrix {M : Odd (LinesOf t s r A)}
    (hs : special (if pos then 1 else -1) M) (hn : normalizes M)
    (hc : transports M x.param.chart y.param.chart)
    (ht : ∀ ν u v, intertwines M u v → y.param.family.atWeight ν u = x.param.family.atWeight ν v) :
    ∃ f : V ≃ₗ[ℂ] V, x.relatedBy y f ∧ matrixOf (x.place.through y.place f) = M := by
  obtain ⟨f,hf,he⟩ := realize_matrix x.place y.place hs hn
  refine ⟨f,⟨hf,?_,(x.character_test y f).mpr (he.symm ▸ ht)⟩,he⟩
  obtain ⟨⟨g,z⟩,rfl,_⟩ := (odd_normalizer _ M).mp ⟨hs,hn⟩
  exact transport_vectors g z he hc

theorem related_equiv [FiniteDimensional ℂ V] (x y : Marked C pos e o) :
    x.Related y ↔ point x.param = point y.param := by
  rw [eq_comm (a := point x.param),
    matrix_conjugacy (if pos then 1 else -1) (Chamber.covariant _ _)]
  constructor
  · rintro ⟨f,hf,_⟩
    exact matrix_of_actual hf
  · rintro ⟨M,hs,hn,hc,ht⟩
    obtain ⟨f,hf,_⟩ := actual_of_matrix (x := x) (y := y) hs hn hc ht
    exact adjust_source hf

end BMSZ.Counting.RealMatrix.TypeBModel
