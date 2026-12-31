import CombUnipotent.Unitary.PrintedGraph

/-! # A sharp criterion for Theorem 12.5 as printed, and rectangular counterexamples -/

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

include h hM hP same in
theorem printed_bijective_iff :
    (∃ e : UnitFixed (diagram xs hs) pq ≃ C.Packet (cv,pq) xs,
      ∀ u, (e u).val = C.M.run false (pupFixed hs P.positive hg pq u)) ↔
    ∀ u : UnitFixed (diagram xs hs) pq, ∀ i, Profile.Room (unitaryFixedEquiv _ _ u).val.val i := by
  constructor
  · rintro ⟨e,he⟩ u
    exact (printed_fixed h hM (P := P) hg u).mp ⟨e u,he u⟩
  · intro hu
    choose f hf using fun u ↦ (printed_fixed h hM (P := P) hg u).mpr (hu u)
    have hi : Function.Injective f := by
      intro u v he
      obtain ⟨w,hw⟩ := (thm_12_5 h hM hP hg same).1.2 (f v)
      have hh := congrArg Subtype.val hw
      have h₁ := (printed_graph h hM hP hg same u w).mp
        ((hf u).symm.trans ((congrArg Subtype.val he).trans hh.symm))
      have h₂ := (printed_graph h hM hP hg same v w).mp ((hf v).symm.trans hh.symm)
      exact (unitaryFixedEquiv _ _).injective (Subtype.ext (Subtype.ext
        (h₁.symm.unique h₂.symm)))
    obtain ⟨_,hc⟩ := packet_count hP same hg
    exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨hi,hc.symm⟩),hf⟩

include h hM hP same in
theorem printed_same (u : UnitFixed (diagram xs hs) pq) :
    let t := pupFixed hs P.positive hg pq u
    C.M.run false t = C.M.run true t ↔ ∀ i, 2 ≤ i%4 →
      (powers t.signData i).1 = (powers t.signData i).2 :=
  (printed_graph h hM hP hg same u u).trans (Profile.same_iff _)

omit hATranslation hAFiltration hAFamilies hACartans in
include h hM in
theorem rectangles (a : Signs) (n : ℕ) (ha : a.1 ≠ a.2) :
    ∃ t : PUP, t.signData = Profile.rectangle a n ∧
      t.shape.colLens = List.replicate (n+3) (a.1+a.2) ∧
      Subsingleton (C.M.rep t.group (C.M.run false t)).V ∧
      C.Result t (C.M.run true t) := by
  obtain ⟨t,he,hc⟩ := rectangular_input a n (by omega)
  have H := inputs h hM
  refine ⟨t,he,hc,?_,C.run H t⟩
  rw [← not_nontrivial_iff_subsingleton,C.printed_iff H,he]
  exact fun hh ↦ Profile.rectangle_no_room a n ha ((Profile.printed_iff _).mpr hh).exists

end Data

end BMSZ.Theory.UnitaryLift
