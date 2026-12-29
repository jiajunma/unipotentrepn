import CombUnipotent.Theory.JAMSPacket
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Basis changes on the actual defining space -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit

/-- Coordinates in the second basis expressed in the first one. -/
def coordinateChange {s : Signature} (b c : BasisAt s) :
    Module.End ℂ (Fin s.dim → ℂ) :=
  (c.trans b.symm).toLinearMap

/-- The transition matrix has columns given by the second basis. -/
def changeMatrix {s : Signature} (b c : BasisAt s) : Mat s.dim :=
  LinearMap.toMatrix' (coordinateChange b c)

/-- The actual bilinear form on the coordinate space. -/
def gramAt {s : Signature} (b : BasisAt s) :
    LinearMap.BilinForm ℂ (Fin s.dim → ℂ) :=
  (standardGroup s).space.B.comp b.toLinearMap b.toLinearMap

/-- Matrix coordinates of a linear endomorphism of the defining space. -/
def columnOperator {s : Signature} (b : BasisAt s)
    (a : Module.End ℂ (standardGroup s).V) : Module.End ℂ (Fin s.dim → ℂ) :=
  b.symm.toLinearMap.comp (a.comp b.toLinearMap)

end BMSZ.Theory.Paper.JAMS.Family
