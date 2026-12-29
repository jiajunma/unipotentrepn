import Mathlib.Data.Finsupp.Encodable
import CombUnipotent.AC.CompactMean
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Local finiteness from regularity of all scalar coefficients -/

noncomputable section
namespace BMSZ.AC.Compact
open Module Analysis.SectionTen.Moment OrbitFibre ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {a : G → Module.End ℂ X} {b : G → Module.End ℂ Y}

variable [FiniteDimensional ℂ V]

open Cardinal in
theorem rank_bound (s : Cover G Q) : Module.rank ℂ (CoverRing.ring s) ≤ ℵ₀ := by
  obtain ⟨J,f,hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp (CoverRing.finite s)
  refine (f.toLinearMap.rank_le_of_surjective hf).trans ?_
  rw [← (MvPolynomial.basisMonomials (↥J) ℂ).mk_eq_rank'']
  exact mk_le_aleph0

/-- All functionals on the orbit span extend. Their restrictions to orbit
vectors embed the full algebraic dual in a countable-dimensional ring. -/
theorem Coefficients.local_finite (ha : Coefficients s a) :
    Mixed.LocallyAlgebraic s a := by
  intro x
  let U := Submodule.span ℂ (Set.range fun g ↦ a g x)
  have hU (g : G) : a g x ∈ U := Submodule.subset_span (Set.mem_range_self g)
  refine ⟨⟨U,?_,hU⟩,ha x⟩
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  let f : Dual ℂ U →ₗ[ℂ] CoverRing.ring s :=
    { toFun := fun l ↦ ⟨_,ha x (l.comp p)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Injective f := by
    intro l r he
    have hh : U ≤ (l.comp p - r.comp p).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.sub_apply,sub_eq_zero]
      exact congrFun (congrArg Subtype.val he) g
    ext u
    have hu := LinearMap.mem_ker.mp (hh u.property)
    have hv : p u.val = u := DFunLike.congr_fun hp u
    rwa [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,hv,sub_eq_zero] at hu
  apply Module.rank_lt_aleph0_iff.mp
  by_contra! h
  exact (rank_lt_rank_dual h).not_ge
    ((f.rank_le_of_injective hf).trans ((rank_bound s).trans h))

theorem Coefficients.product (ha : Coefficients s a) (hb : Coefficients s b)
    {c : G → Module.End ℂ (X ⊗[ℂ] Y)}
    (he : ∀ g x y, c g (x ⊗ₜ[ℂ] y) = a g x ⊗ₜ[ℂ] b g y) : Coefficients s c :=
  hb.tensor ha.local_finite he

end BMSZ.AC.Compact
