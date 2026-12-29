import CombUnipotent.Annihilator.WeightSeries
import CombUnipotent.Annihilator.Multiplicities

/-! # Linkage modulo the root lattice from negative generation -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


theorem total_lattice (m : R.Exponents) : R.total m ∈ R.rootLattice :=
  R.rootLattice.sum_mem fun a _ ↦
    R.rootLattice.nsmul_mem (AddSubgroup.subset_closure a.prop) (m a)

theorem weight_basis (h : R.Lowered) {ν : B.Weight} {M : Fibre D.U} {v : M.V}
    (hv : R.Generates ν M v) :
    ∃ (κ : Type) (b : Basis κ ℂ M.V) (p : κ → List R.positive),
      B.EigenBasis (M := M) b (fun i ↦ ν-R.rho-R.total (R.counts (p i))) ∧
      ∀ i, b i = M.d (word R.lower (p i)) v := by
  let a := fun l ↦ M.d (word R.lower l) v
  obtain ⟨κ,f,_,hs,hi⟩ := exists_linearIndependent' ℂ a
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range (a ∘ f)) := by
    rw [hs]
    exact (h ν M v hv).ge
  refine ⟨κ,Basis.mk hi ht,f,fun i ↦ ?_,fun i ↦ Basis.mk_apply _ _ _⟩
  rw [Basis.mk_apply]
  exact R.weight_word hv.1 (f i)

theorem weight_le (h : R.Lowered) {ν : B.Weight} {M : Fibre D.U} {v : M.V}
    (hv : R.Generates ν M v) {μ : B.Weight} {x : M.V}
    (hx : x ∈ B.spaceAt M (μ-R.rho)) (hn : x ≠ 0) : ∃ m, ν-μ = R.total m := by
  obtain ⟨κ,b,p,hb,_⟩ := R.weight_basis h hv
  obtain ⟨i,hi⟩ := hb.occurrence x hx hn
  refine ⟨R.counts (p i),?_⟩
  change ν-R.rho-R.total (R.counts (p i)) = μ-R.rho at hi
  rw [show ν-μ = ν-R.rho-(μ-R.rho) by abel,← hi,sub_sub_cancel]

end Flag.Roots

namespace Standards
variable {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem label_le (h : R.Lowered) (ν μ : B.Weight) (he : Z.label μ ∈ Z.factors ν) :
    ∃ m, ν-μ = R.total m := by
  obtain ⟨κ,b,p,hb,_⟩ := R.weight_basis h (v := Z.generator ν)
    (M := Z.obj ν) (ν := ν) ⟨(Z.kernel ν).symm.le,Z.cyclic ν⟩
  obtain ⟨v,hn,hv,_⟩ := (Z.quotient μ).2
  obtain ⟨i,hi⟩ := Flag.series_occurrence hb _ (Z.series ν) _ he v (R.highest_weight hv) hn
  refine ⟨R.counts (p i),?_⟩
  change ν-R.rho-R.total (R.counts (p i)) = μ-R.rho at hi
  rw [show ν-μ = ν-R.rho-(μ-R.rho) by abel,← hi,sub_sub_cancel]

theorem linkage_of_lowered (h : R.Lowered) : Z.Linkage := by
  intro ν μ he
  obtain ⟨m,hm⟩ := Z.label_le h ν μ he
  rw [← neg_sub,hm]
  exact R.rootLattice.neg_mem (R.total_lattice m)

end Standards
end BMSZ.Counting.Continuation.AV
