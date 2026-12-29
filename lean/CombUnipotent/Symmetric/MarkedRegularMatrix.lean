import CombUnipotent.Symmetric.MarkedRegularFamily

/-! # Regularity on the line centralizers in their matrix and sheet topologies -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {x : Marked n} {w : Fin n → ℤ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {B : Basis (Fin n) ℂ W} {g : GroupLabel} {s : Signs}

theorem LinearFrame.regular {q : Bool} {X : LinearData q W} (h : x.LinearFrame X B)
    (γ : x.Ordinary false w) (ν : Fin n → ℤ) :
    letI := matrixTopology B
    RegularWeight h.linearEquiv.symm.toMonoidHom
      ((γ.atWeight ν).comp h.linearEquiv.symm.toMonoidHom) (translateWeight w ν) := by
  let := matrixTopology B
  exact (γ.regular ν).comp _ h.linear_homeomorph.symm.continuous

theorem UnitaryFrame.regular {X : UnitaryData W} (h : x.UnitaryFrame X B)
    (γ : x.Ordinary true w) (ν : Fin n → ℤ) :
    letI := matrixTopology B
    RegularWeight h.unitaryEquiv.symm.toMonoidHom
      ((γ.atWeight ν).comp h.unitaryEquiv.symm.toMonoidHom) (translateWeight w ν) := by
  let := matrixTopology B
  exact (γ.regular ν).comp _ h.unitary_homeomorph.symm.continuous

theorem UnitaryFrame.plain_regular {C : Basis (Fin n) ℂ (V g)}
    (h : x.UnitaryFrame (signatureSpace g) C) (hg : g.1 = false)
    (γ : x.Ordinary true w) (ν : Fin n → ℤ) :
    RegularWeight (h.plainEquiv hg).symm.toMonoidHom
      ((γ.atWeight ν).comp (h.plainEquiv hg).symm.toMonoidHom) (translateWeight w ν) :=
  (γ.regular ν).comp _ (h.plain_symm_continuous hg)

theorem UnitaryFrame.cover_regular {C : Basis (Fin n) ℂ (V (true, s))}
    (h : x.UnitaryFrame (signatureSpace (true, s)) C)
    (γ : x.Genuine w) (ν : Fin n → ℤ) :
    RegularWeight ((Det.project x).comp h.coverEquiv.symm.toMonoidHom)
      ((γ.atWeight ν).comp h.coverEquiv.symm.toMonoidHom) (translateWeight w ν) :=
  (γ.regular ν).comp _ h.cover_homeomorph.symm.continuous

end BMSZ.Counting.Symmetric.Marked
