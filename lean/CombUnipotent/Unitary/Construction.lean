import CombUnipotent.Unitary.FixedPacket
import CombUnipotent.Theory.TypeAScoped

/-! # Construction §12.2 from the unitary recursion and Counting (7.11) -/

noncomputable section

namespace BMSZ.Theory.UnitaryLift
open BMSZ.Orbit BMSZ.TypeA BMSZ.TypeA.Induction BMSZ.UnitaryFock
open Module LinearMap

namespace Data
variable {D : LocalData} [hUnitaryTensors : Fact (LocalData.UnitaryTensorsOn D)]
  [hUnitaryOrigin : Fact (LocalData.UnitaryOriginOn D)]
  [hUnitaryPrimitive : Fact (LocalData.UnitaryPrimitiveOn D)]
  [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
  [hUnitaryDuality : Fact (LocalData.UnitaryDualityOn D)]
  [hUnitaryTheta : Fact (LocalData.UnitaryThetaOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)] {C : Data} (h : C ∈ D.unitaryLifts)
    (hM : C.M ∈ D.unitarySystems) {xs : DualPart} {hs : xs.SortedGE}
    {cv : Bool} {pq : Signs} {P : A.Unitary hs cv pq}
    (hP : A.Problem.unitary P ∈ D.typeA) (hg : TypeA.Good cv xs)
    (same : P.model.U = C.Packet (cv,pq) xs)

omit hUnitaryTensors hUnitaryOrigin hUnitaryPrimitive hUnitaryFair hUnitaryDuality hUnitaryTheta
  in
include hP same in
theorem packet_count (hg : TypeA.Good cv xs) :
    Finite (C.Packet (cv,pq) xs) ∧
      Nat.card (C.Packet (cv,pq) xs) = Nat.card (UnitFixed (diagram xs hs) pq) := by
  rw [← same]
  exact ⟨inferInstance,(A.Unitary.eq_7_11 hP hg).1⟩

include hP same in
/-- The counting model uses this very packet as its type of classes.
No parameterization or cardinality of that packet is supplied. The
independent good-parity unitarity theorem is used during the induction. -/
theorem thm_12_5 :
    Function.Bijective (C.construct (inputs h hM) hs P.positive hg pq) ∧
      ∀ x : C.Packet (cv,pq) xs, Unitarizable (C.M.rep (cv,pq) x.val) := by
  obtain ⟨hf,hc⟩ := packet_count hP same hg
  have he := (Nat.bijective_iff_injective_and_card _).mpr
    ⟨C.injective (inputs h hM) hs P.positive hg pq,hc.symm⟩
  refine ⟨he,fun x ↦ ?_⟩
  obtain ⟨u,rfl⟩ := he.2 x
  exact (C.fixed (inputs h hM) hs P.positive hg pq u).2.2.2.2.1

include h hM hP same in
/-- The paragraph after Theorem 12.5 at the level of orbit labels. -/
theorem cycle_bijection (hg : TypeA.Good cv xs) :
    ∃ e : C.Packet (cv,pq) xs ≃ SignFixed (diagram xs hs) pq,
      ∀ x o, Single (C.cycle (cv,pq) xs x.val) o.val.val ↔ e x = o := by
  let f := Equiv.ofBijective _ (thm_12_5 h hM hP hg same).1
  let e := f.symm.trans (unitaryFixedEquiv _ _)
  refine ⟨e,fun x o ↦ ?_⟩
  obtain ⟨u,rfl⟩ := f.surjective x
  have hr : e (f u) = unitaryFixedEquiv _ _ u := by
    simp [e]
  rw [hr]
  have hu := (C.fixed (inputs h hM) hs P.positive hg pq u).2.2.2.2.2
  exact ⟨fun k ↦ Subtype.ext (Subtype.ext (single_unique k hu)),fun ho ↦ ho ▸ hu⟩

end Data

end BMSZ.Theory.UnitaryLift
