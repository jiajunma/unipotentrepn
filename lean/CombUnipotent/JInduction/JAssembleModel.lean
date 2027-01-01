import CombUnipotent.JInduction.JSectionGenerated
import CombUnipotent.JInduction.JBlockRight
import CombUnipotent.JInduction.JBlockCard
import CombUnipotent.JInduction.JBlockRestrict
import CombUnipotent.JInduction.JBlockEvaluate
import CombUnipotent.JInduction.JSectionCompose
import CombUnipotent.JInduction.JProjectSize
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Assemble one subgroup algebra element at each chosen translate. -/
def cosetAssemble [Fintype C] (φ : H →* G) (d : C → G)
    (B : C → MonoidAlgebra ℂ H) : MonoidAlgebra ℂ G :=
  ∑ c : C, MonoidAlgebra.single (d c) (1 : ℂ) * MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ (B c)

end BMSZ.Counting.JInduction
