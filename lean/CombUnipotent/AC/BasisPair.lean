import CombUnipotent.AC.RelativeBracket
import CombUnipotent.AC.CompactOrbits
import CombUnipotent.AC.CompactDifferences

/-! # The full cover and any basis of noncompact directions -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Representation Compact
open Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

theorem delta_coinvariants (ρ : Representation ℂ G X) :
    delta ρ = Coinvariants.ker ρ := by
  refine le_antisymm (inside_le _ fun g x _ ↦
    Submodule.subset_span (Set.mem_range.mpr ⟨(g,x),rfl⟩)) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,x⟩,rfl⟩
  exact difference ρ g x

theorem basis_cov {I : Type} [Fintype I] (T : Operators G V X) (e : Basis I ℂ V)
    (g : G) (i : I) : ∃ c : I → ℂ, ∀ x,
      T.coeff g (T.act (e i) x) = ∑ j, c j • T.act (e j) (T.coeff g x) := by
  refine ⟨fun j ↦ e.repr (T.adj g (e i)) j,fun x ↦ ?_⟩
  rw [T.cov]
  have h := congrArg (fun B ↦ T.act B (T.coeff g x)) (e.sum_repr (T.adj g (e i)))
  simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] using h.symm

variable [FiniteDimensional ℂ V] (M : HC s X) (N : HC s Y)

theorem pair_coefficients : Coefficients s (pair M N).coeff :=
  (of_local (Mixed.local_of_rational M.reg)).product
    (of_local (Mixed.local_of_rational N.reg)) (pair_compact M N)

theorem pair_bracket (hs : ClassicalCover s) (B D : Q.p) (u : X ⊗[ℂ] Y) :
    (pair M N).act B ((pair M N).act D u) - (pair M N).act D ((pair M N).act B u) ∈
    delta (pair M N).coeff := by
  change diagonal M N (axis Q B) (diagonal M N (axis Q D) u) -
    diagonal M N (axis Q D) (diagonal M N (axis Q B) u) ∈ _
  rw [diagonal_lie,delta_coinvariants,← Coinvariants.mk_eq_zero]
  exact compact_zero M N hs ⟨_,compact_bracket B D⟩ u

end BMSZ.AC.Relative
