import CombUnipotent.Annihilator.NegativeSpan
import CombUnipotent.Annihilator.WeightLinkage
import CombUnipotent.Annihilator.Inverse

/-! # Direct support and inversion without a linkage assumption -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]



omit A H in
theorem direct_coset (g : RootGeometry R) (q : Q.Q) (u v : R.weyl)
    (e : Z.mult (lam+q.val) u v ≠ 0) : u⁻¹ * v ∈ R.integralGroup lam :=
  Q.transfer g lam q u v (Z.linkage _ _ (List.count_pos_iff.mp (Nat.pos_of_ne_zero e)))

omit A H in
theorem numbers (translate : Z.RegularTranslation) (compare : Z.BlockComparison) :
    BMSZ.LocalAssumptions.VermaNumbers Z := ⟨translate,compare⟩

/-- Translation and comparison suffice for inversion because linkage
follows from the given Verma presentations. -/
theorem inverse_coset (translate : Z.RegularTranslation) (compare : Z.BlockComparison)
    (u v : R.weyl) (h : u⁻¹ * v ∉ R.integralGroup lam) :
    let _ : BMSZ.LocalAssumptions.VermaNumbers Z := Z.numbers translate compare
    Z.jantzen P c lam u v = 0 := by
  let _ : BMSZ.LocalAssumptions.VermaNumbers Z := Z.numbers translate compare
  exact Z.lemma_3_5 P c lam u v h


end Standards
end BMSZ.Counting.Continuation.AV
