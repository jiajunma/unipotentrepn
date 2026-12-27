import CombUnipotent.Unitary.PrintedRank

/-! # A signed path gives nonzero Whittaker tests for the printed recursion -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

namespace Data
variable (D : Data) (H : D.Inputs) {t : PUP}
include H

theorem printed_test {T : D.A.Mat t} (h : D.A.Chain false t T) :
    D.ModelAt t.group (D.M.run false t) T.op true := by
  induction h with
  | @base t x he =>
    rw [D.M.run_base false he]
    exact (D.base H he).test x ((D.A.corrected x).mp (.base he))
  | @step t x y ht hz _ ih =>
    have hn := D.model_nonzero ih
    have hc := (D.printed_live H t.descend hn).simple
    have hf := (H.completions t ht (D.M.run false t.descend)).full
    have hm : HomModel.Maximal (D.A.space t) (D.A.space t.descend) x.op (-y.op) := by
      cases he : t.shape.colLens with
      | nil => exact (ht he).elim
      | cons a xs =>
        have he' : t.descend.shape.colLens = xs :=
          (shift_cols t.shape).trans (congrArg List.tail he)
        exact HomModel.maximal (a := a) (xs := xs) (he ▸ x.shape)
          (columns_neg (he' ▸ y.shape)) y.self.nonsingular hz
    obtain ⟨e⟩ := H.theta.whittaker t ht _ hc hf x y true hm
    obtain ⟨f,g,hne⟩ := ih
    rw [D.M.run_step false ht]
    exact ⟨e f,e g,e.injective.ne hne⟩

theorem printed_iff (t : PUP) :
    Nontrivial (D.M.rep t.group (D.M.run false t)).V ↔ ∀ i, Profile.Room t.signData i := by
  rw [← D.A.printed]
  constructor
  · intro hn
    obtain ⟨F,hF,_⟩ := (D.printed_live H t hn).orbit
    obtain ⟨x,hx⟩ := D.A.realizes hF
    exact ⟨x,D.A.chain_of_path hF x hx⟩
  · rintro ⟨x,hx⟩
    exact D.model_nonzero (D.printed_test H hx)

theorem zero_iff (t : PUP) :
    Subsingleton (D.M.rep t.group (D.M.run false t)).V ↔ ∃ i, ¬ Profile.Room t.signData i := by
  rw [← not_nontrivial_iff_subsingleton,D.printed_iff H,not_forall]

end Data

end BMSZ.Theory.UnitaryLift
