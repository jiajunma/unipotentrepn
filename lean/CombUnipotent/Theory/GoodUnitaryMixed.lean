import CombUnipotent.Theory.GoodUnitary
import CombUnipotent.Unitary.Construction

/-! # The mixed unitary packet in Construction, Theorems 2.1 and 2.3 -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open TypeA UnitaryFock UnitaryLift InducedUnitary

def smaller (J : A.Reduction) : GroupLabel := (J.cv,residual J.pq J.b.sum)
def larger (J : A.Reduction) : GroupLabel := (J.cv,J.pq)

abbrev Paint (J : A.Reduction) := UnitFixed (diagram J.g J.s.sortedG) (residual J.pq J.b.sum)

/-- Counting uses classes. The last field identifies their induction
relation with a normalized smooth model of the actual packet actions.
Neither the packet bijection nor unitarity of any of its factors is a field. -/
structure Mixed (C : Data) (J : A.Reduction) where
  same : J.good.model.U = C.Packet (smaller J) J.g
  large : J.full.model.U ≃ C.Packet (larger J) J.xs
  linear : Action (GLc J.b)
  fromTrivial : FromTrivial (parabolic J.b) linear
  induction : ∀ v u, J.relates v u →
    Normalized linear (C.M.rep (smaller J) (Equiv.cast same v).val)
      (C.M.rep (larger J) (large u).val)

variable {D : LocalData} [hUnitaryTensors : Fact (LocalData.UnitaryTensorsOn D)]
  [hUnitaryOrigin : Fact (LocalData.UnitaryOriginOn D)]
  [hUnitaryPrimitive : Fact (LocalData.UnitaryPrimitiveOn D)]
  [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hUnitaryDuality : Fact (LocalData.UnitaryDualityOn D)]
  [hUnitaryTheta : Fact (LocalData.UnitaryThetaOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hTopCells : Fact (LocalData.TopCellsOn D)] [hLands : Fact (LocalData.LandsOn D)]
  [hBarbasch : Fact (LocalData.BarbaschOn D)] {C : Data} {J : A.Reduction}
  (M : Mixed C J) (hc : C ∈ D.unitaryLifts) (hm : C.M ∈ D.unitarySystems)
  (hj : J ∈ D.reductions) (hf : A.Problem.unitary J.full ∈ D.typeA)
  (hg : A.Problem.unitary J.good ∈ D.typeA)

/-- The distinguished complex GL parameter is the half of the bad rows.
The small representation uses the contragredient at each nonempty step. -/
def goodAction (C : Data) (J : A.Reduction) (p : Paint J) : Action (C.M.G (smaller J)) :=
  C.M.rep (smaller J) (C.M.run true
    (pupFixed J.s.sortedG J.good.positive J.s.required_good (residual J.pq J.b.sum) p))

include M hc hm hj hf hg

theorem Mixed.parametrization :
    ∃ e : Paint J ≃ C.Packet (larger J) J.xs,
      ∀ p, Normalized M.linear (goodAction C J p) (C.M.rep (larger J) (e p).val) := by
  obtain ⟨f,hf'⟩ := A.Reduction.thm_2_16 hj hf hg
  let a := Equiv.ofBijective _ (Data.thm_12_5 hc hm hg J.s.required_good M.same).1
  let b := Equiv.cast M.same
  refine ⟨((a.trans b.symm).trans f).trans M.large,?_⟩
  intro p
  have h := M.induction (b.symm (a p)) _ ((hf' _ _).mpr rfl)
  rw [show Equiv.cast M.same (b.symm (a p)) = a p from b.apply_symm_apply _] at h
  exact h

theorem Mixed.unitary (x : C.Packet (larger J) J.xs) :
    Unitarizable (C.M.rep (larger J) x.val) := by
  obtain ⟨e,he⟩ := M.parametrization hc hm hj hf hg
  obtain ⟨p,rfl⟩ := e.surjective x
  refine (he p).unitarizable (gl_unitary M.fromTrivial) ?_ (e p).prop.1.2
  exact (Data.thm_12_5 hc hm hg J.s.required_good M.same).2
    (C.construct (Data.inputs hc hm) J.s.sortedG J.good.positive J.s.required_good _ p)

end BMSZ.Theory.GoodUnitary
