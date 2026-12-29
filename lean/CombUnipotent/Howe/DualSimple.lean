import CombUnipotent.Howe.AdjointAverage
import CombUnipotent.Howe.RankOneImage

/-!
# Topological simplicity on the opposite side of a pairing

A nonzero invariant subspace of the second representation separates
the first by cyclicity. Compact convolution then forces its closure
to be the whole second space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
open Theory Theory.InducedUnitary BMSZ.Howe
open MeasureTheory QuotientDual

attribute [local instance] dk_compact dk_count dk_open dk_finite dk_inv dk_right

variable {A : ClassicalGroup} {d : A.CoverData} {X U : Action A.G}
  {J : Pairing X.V U.V} (hx : CasselmanWallach d (operators X))
  (hu : SmoothModerate A (operators U)) (b : QuotientDual.Paired (operators X) (operators U) J)
  (sx : X.Simple)

include b sx

theorem invariant_separates {N : Submodule ℂ U.V}
    (hi : ∀ g u, u ∈ N → U.act g u ∈ N) (hn : N ≠ ⊥)
    (x : X.V) (h : ∀ u ∈ N, J x u = 0) : x = 0 := by
  by_contra hx'
  apply hn
  apply bot_unique
  intro u hu'
  apply b.right
  intro y
  let L : X.V →L[ℂ] ℂ := ⟨J.flip u,b.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have he : orbit (operators X) x ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change J (operators X g x) u = 0
    have hh : J x (operators U g⁻¹ u) = 0 := h _ (hi _ _ hu')
    rwa [b.adjoint,inv_inv] at hh
  have ht := Submodule.topologicalClosure_minimal _ he L.isClosed_ker
  rw [simple_orbit (operators X) sx.2 hx'] at ht
  exact ht (Submodule.mem_top (x := y))

include hx hu in
theorem opposite_simple : U.Simple := by
  have := hu.poly
  constructor
  · have := sx.1
    obtain ⟨x,hx'⟩ := exists_ne (0 : X.V)
    by_contra hn
    have := not_nontrivial_iff_subsingleton.mp hn
    exact hx' (b.left x fun u ↦ by rw [Subsingleton.elim u 0,map_zero])
  intro N hc hi
  by_cases hn : N = ⊥
  · exact Or.inl hn
  right
  apply top_unique
  intro u _
  have := Moment.separating_quotient hc
  apply (Submodule.Quotient.mk_eq_zero N).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_zero]
  let M := L.comp N.mkQL
  have ht : Continuous fun k : A.native.K ↦ M (operators U k.val⁻¹ u) :=
    M.continuous.comp ((hu.strong u).comp continuous_subtypeVal.inv)
  have he := OpenCell.Kernels.detect (dk := A.dk) A.native.separates ht (fun κ hk hf ↦ by
    obtain ⟨x,he⟩ := adjoint_functional hx hu b hk hf M
    have h : x = 0 := invariant_separates b sx hi hn x (by
      intro v hv
      rw [he]
      have hz (k : A.native.K) : M (operators U k.val⁻¹ v) = 0 := by
        exact (congrArg L ((Submodule.Quotient.mk_eq_zero N).mpr (hi k.val⁻¹ v hv))).trans
          (map_zero L)
      simp only [hz,mul_zero,integral_zero])
    rw [← he,h,map_zero,LinearMap.zero_apply]) 1
  change M (operators U (1 : A.G)⁻¹ u) = 0 at he
  rw [inv_one,map_one] at he
  exact he

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
