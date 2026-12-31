import CombUnipotent.Theory.GoodUnitaryThree
import CombUnipotent.Theory.PaperTypeA

/-! # Unitarity for every class of a unitary group or its double cover -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open TypeA UnitaryLift

/-- Match the actual packet with a registered reduction in Counting.
No mixed model is required in the good-parity or empty cases. -/
structure Registered (D : LocalData) (C : Data) (xs : DualPart) (cv : Bool) (pq : Signs) where
  J : A.Reduction
  orbit : J.xs = xs
  cover : J.cv = cv
  signs : J.pq = pq
  reduction : J ∈ D.reductions
  full : A.Problem.unitary J.full ∈ D.typeA
  good : A.Problem.unitary J.good ∈ D.typeA
  model : Mixed C J

variable {D : LocalData} {C : Data} {xs : DualPart} {hs : xs.SortedGE}
  {cv : Bool} {pq : Signs} {P : A.Unitary hs cv pq}

/-- The GL blocks and residual orbit are forced by the full parameter. -/
theorem Registered.blocks (B : Registered D C xs cv pq) :
    parityRows xs (required cv xs) = B.J.g ∧ halfOther xs (required cv xs) = B.J.b := by
  have h := B.J.s.unique B.J.hs
  rw [B.orbit,B.cover] at h
  exact h

variable [hUnitaryTensors : Fact (LocalData.UnitaryTensorsOn D)]
  [hUnitaryOrigin : Fact (LocalData.UnitaryOriginOn D)]
  [hUnitaryPrimitive : Fact (LocalData.UnitaryPrimitiveOn D)]
  [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hUnitaryDuality : Fact (LocalData.UnitaryDualityOn D)]
  [hUnitaryTheta : Fact (LocalData.UnitaryThetaOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hTopCells : Fact (LocalData.TopCellsOn D)] [hLands : Fact (LocalData.LandsOn D)]
  [hBarbasch : Fact (LocalData.BarbaschOn D)]
  (hc : C ∈ D.unitaryLifts) (hm : C.M ∈ D.unitarySystems)
  (hP : A.Problem.unitary P ∈ D.typeA) (same : P.model.U = C.Packet (cv,pq) xs)

include hc hm in
theorem Registered.unitary (B : Registered D C xs cv pq) :
    ∀ x : C.Packet (cv,pq) xs, Unitarizable (C.M.rep (cv,pq) x.val) := by
  have hu : ∀ x : C.Packet (B.J.cv,B.J.pq) B.J.xs,
      Unitarizable (C.M.rep (B.J.cv,B.J.pq) x.val) :=
    B.model.unitary hc hm B.reduction B.full B.good
  rw [B.orbit,B.cover,B.signs] at hu
  exact hu

include hP same

omit hUnitaryTensors hUnitaryOrigin hUnitaryPrimitive hUnitaryFair hUnitaryDuality hUnitaryTheta
  hTopCells hLands hBarbasch in
theorem support :
    Nonempty (C.Packet (cv,pq) xs) ↔ Paired xs (required cv xs) ∧
      (halfOther xs (required cv xs)).sum +
        DualPart.Iteration.evenRowSum (parityRows xs (required cv xs)) ≤ min pq.1 pq.2 := by
  rw [← same]
  exact A.Unitary.signature_support hP

omit hUnitaryTensors hUnitaryOrigin hUnitaryPrimitive hUnitaryFair hUnitaryDuality hUnitaryTheta
  hTopCells hLands hBarbasch in
theorem eligible (x : C.Packet (cv,pq) xs) :
    ∃ g b, Split xs (required cv xs) g b ∧
      b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 := by
  obtain ⟨hp,hl⟩ := (support hP same).mp ⟨x⟩
  exact ⟨_,_,hp.split hs,hl⟩

omit hUnitaryTensors hUnitaryOrigin hUnitaryPrimitive hUnitaryFair hUnitaryDuality hUnitaryTheta
  hTopCells hLands hBarbasch in
theorem empty_of_invalid
    (h : ∀ g b, Split xs (required cv xs) g b →
      min pq.1 pq.2 < b.sum + DualPart.Iteration.evenRowSum g) :
    IsEmpty (C.Packet (cv,pq) xs) := by
  constructor
  intro x
  obtain ⟨g,b,s,hl⟩ := eligible hP same x
  exact (h g b s).not_ge hl

omit hP same hUnitaryTensors hUnitaryOrigin hUnitaryPrimitive hUnitaryFair hUnitaryDuality
  hUnitaryTheta hTopCells hLands hBarbasch in
theorem cover_odd_empty {P' : A.Unitary hs true pq}
    (hP' : A.Problem.unitary P' ∈ D.typeA) (same' : P'.model.U = C.Packet (true,pq) xs)
    (ho : xs.sum % 2 = 1) : IsEmpty (C.Packet (true,pq) xs) :=
  ⟨fun x ↦ cover_odd hs ho ((support hP' same').mp ⟨x⟩).1⟩

include hc hm in
/-- The model comparison is needed only when the half of the bad part
is nonempty and the complete signature condition holds. -/
theorem unitary (models : ∀ g b, Split xs (required cv xs) g b → b ≠ [] →
    b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 →
    Nonempty (Registered D C xs cv pq))
    (x : C.Packet (cv,pq) xs) : Unitarizable (C.M.rep (cv,pq) x.val) := by
  by_cases hg : TypeA.Good cv xs
  · exact (Data.thm_12_5 hc hm hP hg same).2 x
  obtain ⟨g,b,s,hl⟩ := eligible hP same x
  have hb : b ≠ [] := by
    intro he
    apply hg
    intro k hk
    apply s.good k
    rw [← s.merge,(glRaw_perm g b).mem_iff,he] at hk
    simpa using hk
  exact (models g b s hb hl).some.unitary hc hm x

end BMSZ.Theory.GoodUnitary
