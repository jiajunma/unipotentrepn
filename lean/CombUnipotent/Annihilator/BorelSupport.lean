import CombUnipotent.Annihilator.Orbit

/-!
# The support of a highest weight vector is inside the orbital slice

The degree zero part of a Borel relation disappears in the first
symbol. We keep the left ideal of a vector separate from its
two-sided module annihilator throughout this argument.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module MvPolynomial Wall
open scoped Classical Pointwise

namespace PBW
variable {R E : Type} [Ring R] [Algebra ℂ R] [AddCommGroup E] [Module ℂ E]
    (P : PBW E R) (J : Submodule R R)

theorem symbol_relation (a : Coordinate P.filt.V) (t : ℂ)
    (h : ((coordinates P.filt).choose a).val - algebraMap ℂ R t ∈ J) :
    (X a : Poly P.filt.V) • identity_symbol P.filt ∈ graded_ideal P.filt J := by
  let F := filtration P.filt
  let w : F.space 2 := generator P.filt a
  have e : (X a : Poly P.filt.V) • identity_symbol P.filt = F.term 2 w := by
    have he := F.term_act 1 (identity_term P.filt) a
    have hx : (⟨_,F.step a 1 _ (identity_term P.filt).prop⟩ : F.space 2) = w := by
      apply Subtype.ext
      exact mul_one _
    rw [hx] at he
    exact he.symm
  rw [e]
  have hy : algebraMap ℂ R t ∈ F.space 1 := by
    change algebraMap ℂ R t ∈ P.filt.V ^ 0
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨_,rfl⟩
  let y : F.space 2 := ⟨_,F.mono (Nat.le_succ 1) hy⟩
  have hz : F.term 2 y = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    intro i
    change (if i+1 = 2 then algebraMap ℂ R t else 0) ∈ F.space i
    split
    · next e => exact (show 1 = i by omega) ▸ hy
    exact Submodule.zero_mem _
  have hm := firstTerms_mem (F := F) (S := J.restrictScalars ℂ) (x := w-y) h
  rw [map_sub,hz,sub_zero] at hm
  exact hm

theorem kills_symbol {ξ : Dual ℂ E} (hξ : ξ ∈ P.support J) (x : E) (t : ℂ)
    (h : (P.gen x).val - algebraMap ℂ R t ∈ J) : ξ x = 0 := by
  obtain ⟨l,rfl,hl⟩ := hξ
  obtain ⟨a,ha⟩ := (coordinates P.filt).choose_spec (P.gen x)
  have he := hl _ (P.symbol_relation J a t (by rwa [ha]))
  rw [eval_X,LinearMap.comp_apply,ha] at he
  exact he

end PBW

variable {D : LieData} {B : Flag D} (R : B.Roots) {M : Fibre D.U}

theorem Flag.Roots.borel_support (ν : B.Weight) (v : M.V)
    (hv : R.relations ν ≤ PBW.relations M v) : D.pbw.cyclic M v ⊆ B.orthogonal := by
  intro ξ hξ x hx
  refine D.pbw.kills_symbol _ hξ x ((ν-R.rho) (B.pr ⟨x,hx⟩)) ?_
  exact hv (Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩)

theorem Flag.Roots.cyclic_slice (ν : B.Weight) (v : M.V)
    (hv : R.relations ν ≤ PBW.relations M v) (O : D.Orbit) (he : D.pbw.av M = O.variety) :
    D.pbw.cyclic M v ⊆ B.slice O :=
  Set.subset_inter ((D.pbw.cyclic_subset M v).trans he.subset) (R.borel_support ν v hv)

end BMSZ.Counting.Continuation.AV
