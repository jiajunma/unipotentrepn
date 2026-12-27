import CombUnipotent.Analysis.OpenCellCompactMetaplecticFrame

/-! # The complementary split signature in the six native families -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}

open Polar.Lie Classification
open OpenCell.Compact.Wallach
namespace NativeDecomposition

variable {s : Signature} {r : ℕ}
open ActualMargins
variable (h : Split s A.sig U.sig r)

include h in
theorem residual :
    ∃ t : Signature, t.p = r ∧ t.q = r ∧ t.copies*t.rank = r ∧
      Polar.Lie.sign t = Polar.Lie.sign A.sig ∧ grading t = grading A.sig := by
  let k := if A.sig.kind = .B then Kind.D else A.sig.kind
  have hr : A.sig.kind = .Cstar ∨ A.sig.kind = .Dstar → r % 2 = 0 := by
    intro he
    apply h.kappa_even
    rw [h.src] at he
    cases e : s.kind <;> simp [e,Kind.dual] at he ⊢
  have hv : RootDensity.Valid k r r := by
    cases e : A.sig.kind <;> simp [k,e,RootDensity.Valid] at hr ⊢ <;> omega
  refine ⟨⟨k,r,r,hv⟩,rfl,rfl,?_⟩
  cases e : A.sig.kind <;>
    simp [k,e,Signature.copies,Signature.rank,Polar.Lie.sign,Polar.Lie.diagonal,grading] at hr ⊢ <;>
    omega

include h in
theorem exists_complement :
    ∃ (t : Signature) (X : Defining.{0} t (fun _ : Unit ↦ 0)), Matched X.space t ∧
      t.p = r ∧ t.q = r ∧ t.copies*t.rank = r ∧
      A.space.ε = X.space.ε ∧ A.space.d = X.space.d := by
  obtain ⟨t,hp,hq,hc,he,hd⟩ := residual h
  obtain ⟨X,hX⟩ := passive_exists t
  exact ⟨t,X,hX,hp,hq,hc,A.native.matched.eps.trans (hX.eps.trans he).symm,
    A.native.matched.d.trans (hX.d.trans hd).symm⟩

end NativeDecomposition
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
