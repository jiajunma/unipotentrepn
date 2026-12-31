import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketForms

/-! # Two successive subquotients of the inducing pair

The rank argument uses the actual kernel of one quotient and its
subquotients. All compact operators are retained.
-/

noncomputable section
namespace BMSZ.AC.PacketDescent

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The subpair on a subspace invariant under both actions. -/
def Pair.part (M : Pair s) (U : M.action.Parts) : Pair s where
  E := ↥U.val
  action := HC.sub U.prop

/-- The actual quotient with its induced action of every compact component. -/
def Pair.factor (M : Pair s) (U : M.action.Parts) : Pair s where
  E := M.E ⧸ U.val
  action := HC.quotient U.prop

end BMSZ.AC.PacketDescent
