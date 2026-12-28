import CombUnipotent.Theory.SiegelCongruenceBuild

/-! # A common denominator for adjacent highest symmetric polynomials -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

variable {i : Fin n} (h : Adjacent x y i)

include h in
theorem adjacent_realize {a : ℤ} (ha : ∀ j, 0 ≤ under x i a j) :
    ∃ p, Model p (under x i a) ∧
      Model (minor n i.val * p) (liftWeight x a) ∧
      Model (minor n (i.val+1) * p) (liftWeight y a) := by
  obtain ⟨l,_,hl⟩ := Finset.univ.exists_max_image (under x i a) ⟨i,Finset.mem_univ _⟩
  obtain ⟨p,hp⟩ := build (h.lower a) (under x i a l).toNat
    (fun j ↦ ⟨ha j,(hl j (Finset.mem_univ _)).trans (by omega)⟩)
  refine ⟨p,hp,?_,?_⟩
  · rw [← recover x i a]
    exact hp.extend i.isLt.le
  rw [← h.upper a]
  exact hp.extend i.isLt

include h in
theorem adjacent_pair :
    ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
      0 < (pairing (pderiv (diagonal i) q) p).re := by
  obtain ⟨a,ha⟩ := shift_exists x i
  obtain ⟨r,hr,hp,hq⟩ := adjacent_realize h ha
  exact ⟨a,_,_,hp,hq,SiegelJacobi.positive i hr.flag⟩

end BMSZ.Theory.SiegelCongruence
