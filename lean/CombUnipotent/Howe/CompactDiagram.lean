import CombUnipotent.Howe.CompactMetaplectic
import CombUnipotent.MYD.Diagram

/-!
# The BV columns on a painted real form

Only the combinatorial signed diagram is used here.
A definite signature forces all boxes into its first column.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
open DualPart Orbit.SYD Counting _root_.Quaternionic

theorem painted_diagram {xs : DualPart} (p : Paint xs) :
    ∃ E : SYD, HasShape E (bvCols xs (root p.kind)) ∧ SYD.sig E = p.sign := by
  cases p with
  | plain τ w h ht =>
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (cycle_nonzero h ht).1
    refine ⟨r.2.unmark,?_,?_⟩
    · change HasShape _ (bvCols xs (root (ordinary τ.γ)))
      rw [show bvCols xs (root (ordinary τ.γ)) = bvCols xs τ.γ by cases τ.γ <;> rfl]
      exact (cycle_diagram h ht hr).shape
    change SYD.sig r.2.unmark = τ.signature
    have z := (τ.cycle_valid_sign w r hr).2
    rw [unmark_sig] at z
    simpa only [Prod.mk.injEq,Int.ofNat_inj,← Prod.ext_iff] using z
  | symp h t => exact ⟨rowsOfC h t,((fixed_C h).valid t).2,(fixed_C h).signature t⟩
  | orth h t => exact ⟨rowsOfD h t,((fixed_D h).valid t).2,(fixed_D h).signature t⟩

theorem tail_signature (E : SYD) :
    SYD.sig E = ((SYD.sig E.tail).1 + (fc E).1,(SYD.sig E.tail).2 + (fc E).2) := by
  cases E with
  | nil => rfl
  | cons a E => simp [SYD.sig,fc]; omega

theorem definite_tail (E : SYD) (h : (SYD.sig E).1 = 0 ∨ (SYD.sig E).2 = 0) :
    SYD.sig E.tail = (0,0) := by
  induction E with
  | nil => rfl
  | cons a E ih =>
    simp only [SYD.sig,List.tail_cons] at h ⊢
    have h₀ := ih (by omega)
    have e := tail_signature E
    rw [h₀] at e
    simp only [zero_add,Prod.mk.eta] at e
    rw [e] at h ⊢
    exact Prod.ext (by simp; omega) (by simp; omega)

theorem definite_shape {E : SYD} {xs : DualPart} (h : (SYD.sig E).1 = 0 ∨ (SYD.sig E).2 = 0)
    (q : HasShape E xs) (hs : xs.SortedGE) : xs.tail.sum = 0 := by
  have hx : Orbit.first (cols E) = Orbit.first xs := q 0
  have he := q.size hs
  rw [sum_split (cols E),sum_split xs,hx,tail_cols] at he
  have hz := sig_total E.tail
  rw [definite_tail E h] at hz
  omega

end BMSZ.Howe.SmoothTower
