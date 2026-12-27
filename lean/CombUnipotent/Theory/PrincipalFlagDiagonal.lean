import CombUnipotent.Theory.PrincipalFlagOrder

/-! # The diagonal projection in the order of the original flag -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n r : ℕ} {b : DualPart}
variable {D : Model C G} {F : Frame C n} {e : Fin n ≃ Slots b}

/-- This ordering does not depend on a painting. -/
def diagonal (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b) :
    minimal D F e →* Torus n :=
  (FineVogan.coordinates e.symm).comp (factors D F e)

def entry (g : minimal D F e) : Matrix (Slots b) (Slots b) ℝ :=
  (D.levi F e (inclusion D F e g)).val.val

theorem diagonal_entry (g : minimal D F e) (i : Fin n) :
    (diagonal D F e g i).val = entry g (e i) (e i) := rfl

theorem diagonal_slot (g : minimal D F e) (i : Slots b) :
    entry g i i = (diagonal D F e g (e.symm i)).val := by
  rw [diagonal_entry,Equiv.apply_symm_apply]

theorem entry_upper (g : minimal D F e) {i j : Slots b} (h : slot j < slot i) :
    entry g i j = 0 := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  rcases Prod.Lex.toLex_lt_toLex.mp h with hl|⟨he,hl⟩
  · exact (D.levi F e (inclusion D F e g)).property hl
  obtain rfl : j = i := Fin.ext he
  exact (factors D F e g).property j hl

theorem column (g : minimal D F e) (j : Slots b) :
    (D.act g.val).val (F.inl (Pi.single (e.symm j) 1)) =
      F.inl (fun k ↦ (entry g (e k) j : ℂ)) := by
  have h := D.levi_restricts F e (inclusion D F e g) (Pi.single (e.symm j) 1)
  refine h.trans (congrArg F.inl ?_)
  funext k
  rw [Matrix.mulVec_single]
  change (entry g (e k) (e (e.symm j)) : ℂ) * 1 = _
  rw [Equiv.apply_symm_apply,mul_one]

theorem continuous_diagonal [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : D.Coefficients) (F : Frame C n) (e : Fin n ≃ Slots b) :
    Continuous (diagonal D F e) :=
  (FineVogan.coordinates_continuous e.symm).comp (FineRefine.factors_continuous D F e hc)

end BMSZ.Theory.PrincipalFlag
