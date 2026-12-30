import CombUnipotent.AC.HomRatio
import CombUnipotent.AC.HomParity
import CombUnipotent.AC.HomCompactPainting

/-! # The two determinant characters on the signed compact groups -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open Theory.Paper.JAMS.PolarPath
/-- In the Hom convention the target uses plus over minus. -/
def targetVacuum (g h : GroupLabel) : blockCover g →* ℂˣ :=
  ratio g.1 h.2.1 h.2.2 (sheet g)
    ((detPlus g).comp (base g)) ((detMinus g).comp (base g))

/-- The dual action on the source reverses the two determinants. -/
def sourceVacuum (g h : GroupLabel) : blockCover h →* ℂˣ :=
  ratio h.1 g.2.1 g.2.2 (sheet h)
    ((detMinus h).comp (base h)) ((detPlus h).comp (base h))

def vacuum (g h : GroupLabel) : blockCover g × blockCover h →* ℂˣ :=
  ((targetVacuum g h).comp (MonoidHom.fst _ _)) *
    ((sourceVacuum g h).comp (MonoidHom.snd _ _))

/-- The scalar factor of the actual small compact group on the polynomial side. -/
def smallTwist (g h : GroupLabel) : compactPart h →* ℂ :=
  (Units.coeHom ℂ).comp ((sourceVacuum g h).comp (complexify h))

/-- Simultaneous reindexing to the axes used for the Lie operators. -/
def onAxes {n : ℕ} {g : GroupLabel} (e : Fin n ≃ Axis g) (x : blockCover g) :=
  Matrix.reindex e.symm e.symm (direct _ (base g x))

/-- The mixed matrix of the creation space, in the order of the two factors. -/
def creationMatrix {N n : ℕ} {g h : GroupLabel} (e : Fin N ≃ Axis g)
    (f : Fin n ≃ Axis h) (x : blockCover g) (y : blockCover h) :
    Matrix (Fin N × Fin n) (Fin N × Fin n) ℂ :=
  let σ := sameSign (positive g ∘ e) (positive h ∘ f)
  let u := Equiv.prodComm (Fin n) (Fin N)
  let v := Equiv.refl (Fin N × Fin n)
  mix σ (along u (onAxes e x)) (along u (onAxes e x⁻¹)ᵀ) *
    mix σ (along v (onAxes f y⁻¹)ᵀ) (along v (onAxes f y))

end BMSZ.AC.TypeA.HomCompact
