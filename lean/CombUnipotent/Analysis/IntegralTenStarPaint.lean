import CombUnipotent.MYD.StarMarkProgram
import CombUnipotent.CountingProof.QuaternionicCoefficients
import CombUnipotent.CountingProof.QuaternionicDescent
import CombUnipotent.Analysis.IntegralTenStarProgram

/-! # Actual extended paintings and their marked tails -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace Star
open DualPart _root_.Quaternionic

variable {S A : Stage} {x : ℕ} {xs : DualPart} {τ υ : PBP} {w : PPSet} {γ : RootType}
 {E : ILS}

theorem labelC (h : OrbitInput xs .C) (t : ExtC xs) (hr : S.rows = xs)
    (hk : S.sig.kind = .Cstar) (hp : S.signs = t.2.sign)
    (hv : S.cycle = markedC h t) : Label S .C (reduceC h t).diagram := by
  have he : rowsOfC h t = (reduceC h t).diagram.unmark := by
    rw [rowsOfC,Function.comp_apply,evalC,foldC_eq]
  refine ⟨Or.inl ⟨rfl,hk⟩,hr.symm ▸ h,?_,?_,?_,?_,?_⟩
  · rw [hr]
    exact (nonempty_C h).1.mp ⟨t⟩
  · rw [hk]
    exact (reduceC h t).diagram_typed
  · rw [hr,← he]
    exact ((fixed_C h).valid t).2
  · rw [← he,hp]
    exact ((fixed_C h).signature t).symm
  · rw [hv,markedC,linearC_eq,foldC_eq]

theorem labelD (h : OrbitInput xs .D) (t : ExtD xs) (hr : S.rows = xs)
    (hk : S.sig.kind = .Dstar) (hp : S.signs = t.2.signature)
    (hv : S.cycle = markedD h t) : Label S .D (reduceD h t).diagram := by
  have he : rowsOfD h t = (reduceD h t).diagram.unmark := by
    rw [rowsOfD,Function.comp_apply,evalD,foldD_eq]
  refine ⟨Or.inr ⟨rfl,hk⟩,hr.symm ▸ h,?_,?_,?_,?_,?_⟩
  · rw [hr]
    exact (nonempty_D h).1.mp ⟨t⟩
  · rw [hk]
    exact (reduceD h t).diagram_typed
  · rw [hr,← he]
    exact ((fixed_D h).valid t).2
  · rw [← he,hp]
    exact ((fixed_D h).signature t).symm
  · rw [hv,markedD,linearD_eq,foldD_eq]

def descendC' {x : ℕ} : {xs : DualPart} → OrbitInput (x :: xs) .C →
    ExtC (x :: xs) → ExtD xs
  | [], h, t => descendExtC_single h t
  | _ :: _, h, t => descendExtC h t

theorem tailC (h : OrbitInput (x :: xs) .C) (t : ExtC (x :: xs)) :
    (reduceD h.tail (descendC' h t)).diagram = (reduceC h t).diagram.tail := by
  cases xs
  · unfold descendC' descendExtC_single
    exact congrArg DStar.diagram ((reduceD h.tail).apply_symm_apply _)
  · unfold descendC' descendExtC
    exact congrArg DStar.diagram ((reduceD h.tail).apply_symm_apply _)

theorem tailD (h : OrbitInput (x :: xs) .D) (t : ExtD (x :: xs)) :
    (reduceC h.tail (descendExtD h t)).diagram = (reduceD h t).diagram.tail := by
  exact congrArg CStar.diagram ((reduceC h.tail).apply_symm_apply
    (descentD (input_D h).tail.separated (input_D h).left (reduceD h t)))

end Star

end InductionStep

end BMSZ.Analysis.SectionTen
