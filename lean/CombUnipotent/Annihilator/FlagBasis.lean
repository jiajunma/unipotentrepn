import CombUnipotent.Annihilator.NegativeIndependent
import CombUnipotent.Annihilator.SplitWord

/-! # The PBW basis adapted to a Borel and a highest weight -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

variable {ι : Type} (b : Basis ι ℂ B.b)


def combined : ι ⊕ R.positive → D.L :=
  Sum.elim (fun i ↦ (b i).val) R.negative

theorem combined_independent : LinearIndependent ℂ (R.combined b) :=
  LinearIndependent.sumElim_of_quotient (M' := B.b.toSubmodule) (f := fun i ↦ b i)
    b.linearIndependent R.negative R.negative_independent

theorem combined_span : ⊤ ≤ Submodule.span ℂ (Set.range (R.combined b)) := by
  rw [← R.triangular_span]
  apply sup_le
  · intro x hx
    let V := Submodule.span ℂ (Set.range (R.combined b))
    have hm : Submodule.span ℂ (Set.range b) ≤ V.comap B.b.incl.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span (show (b i).val ∈ Set.range (R.combined b) from ⟨Sum.inl i,rfl⟩)
    exact hm (b.mem_span ⟨x,hx⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨Sum.inr i,rfl⟩

def triangularBasis : Basis (ι ⊕ R.positive) ℂ D.L :=
  Basis.mk (R.combined_independent b) (R.combined_span b)

theorem triangular_eq (i : ι ⊕ R.positive) : R.triangularBasis b i = R.combined b i :=
  Basis.mk_apply _ _ _

def shiftFor (ν : B.Weight) : ι ⊕ R.positive → ℂ :=
  Sum.elim (fun i ↦ (ν-R.rho) (B.pr (b i))) (fun _ ↦ 0)

def upper (ν : B.Weight) : B.b →ₗ[ℂ] D.U :=
  D.gen.comp B.b.incl.toLinearMap -
    (Algebra.linearMap ℂ D.U).comp ((ν-R.rho).comp B.pr)

theorem upper_eq (ν : B.Weight) (X : B.b) :
    R.upper ν X = D.letter X.val ((ν-R.rho) (B.pr X)) := rfl

/-- Negative factors first, then the Borel translated by the character. -/
def splitBasis (ν : B.Weight) : Basis (Multiset R.positive × Multiset ι) ℂ D.U :=
  Word.basis (R.triangularBasis b) (R.shiftFor b ν) B.reductive Word.pair Word.pair_bijective

theorem split_eq (ν : B.Weight) (s : Multiset R.positive) (t : Multiset ι) :
    R.splitBasis b ν (s,t) = word R.lower s.toList * word (fun i ↦ R.upper ν (b i)) t.toList := by
  let y := D.shifted (R.triangularBasis b) (R.shiftFor b ν)
  have L : (fun i ↦ y (Sum.inr i)) = R.lower := by
    funext i
    unfold y
    rw [LieData.shifted,R.triangular_eq]
    change D.gen (R.negative i) - algebraMap ℂ D.U 0 = _
    rw [map_zero,sub_zero]
    rfl
  have U : (fun i ↦ y (Sum.inl i)) = fun i ↦ R.upper ν (b i) := by
    funext i
    unfold y
    rw [LieData.shifted,R.triangular_eq]
    rfl
  rw [splitBasis,Word.basis_eq,Word.pair_word]
  exact congrArg₂ (· * ·) (congrArg (fun f ↦ word f s.toList) L)
    (congrArg (fun f ↦ word f t.toList) U)

end Flag.Roots
end BMSZ.Counting.Continuation.AV
