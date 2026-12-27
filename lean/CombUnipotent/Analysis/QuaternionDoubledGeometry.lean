import CombUnipotent.Analysis.QuaternionDoubledRestriction
import CombUnipotent.Analysis.QuaternionFourTopology

/-! # The polynomial Cartan geometry of the enlarged orthogonal target -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

def geometry : RadialPolynomial.Geometry QFour.coord (Fin 2) where
  exp := QFour.a
  incl := LinearMap.id
  radial := QFour.coord_idem
  square := ∑ i, MvPolynomial.X i ^ 2
  trace z := by
    simp only [MvPolynomial.eval_sum,MvPolynomial.eval_pow,MvPolynomial.eval_X]
    exact (QFour.radial_sq z).symm

theorem coord_embed (h : Ostar) : QFour.coord (embed h) = QMat.embedded h :=
  QFour.coord_block h

def embedding : Ostar →* QFour.G :=
  QFour.blockHom.comp (MonoidHom.prod (MonoidHom.id Ostar) 1)

theorem embedding_eq (h : Ostar) : embedding h = embed h := rfl

theorem continuous_embed : Continuous embed :=
  QFour.block_cont.comp (continuous_id'.prodMk continuous_const)


end BMSZ.Analysis.Principal.Model.Doubled
