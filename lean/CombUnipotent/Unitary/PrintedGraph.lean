import CombUnipotent.Unitary.PrintedTest
import CombUnipotent.Unitary.Construction
import CombUnipotent.Unitary.Rectangles

/-! # Compute exactly which packet member a nonzero printed lift gives -/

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

omit hATranslation hAFiltration hAFamilies hACartans in
include h hM in
theorem printed_fixed (u : UnitFixed (diagram xs hs) pq) :
    let t := pupFixed hs P.positive hg pq u
    let x := C.M.run false t
    (∃ y : C.Packet (cv,pq) xs, y.val = x) ↔ ∀ i, Profile.Room t.signData i := by
  let t := pupFixed hs P.positive hg pq u
  have he : t.group = (cv,pq) := Prod.ext rfl u.property
  have hl : t.shape.colLens = xs := YoungDiagram.colLens_ofColLens P.positive
  have H := inputs h hM
  dsimp only
  rw [← C.printed_iff H]
  constructor
  · rintro ⟨y,hy⟩
    rw [← hy,he]
    exact y.property.1.2.1
  · intro hn
    have p := C.printed_live H t hn
    have hp := And.intro p.simple (H.classical.primitive t _ p.simple p.bound)
    rw [he,hl] at hp
    exact ⟨⟨_,hp⟩,rfl⟩

include h hM hP same in
theorem printed_graph (u v : UnitFixed (diagram xs hs) pq) :
    C.M.run false (pupFixed hs P.positive hg pq u) =
      C.M.run true (pupFixed hs P.positive hg pq v) ↔
    Profile.Tracks false (unitaryFixedEquiv _ _ u).val.val (unitaryFixedEquiv _ _ v).val.val := by
  let t := pupFixed hs P.positive hg pq u
  let H := inputs h hM
  let w := C.construct H hs P.positive hg pq v
  have hv := (C.fixed H hs P.positive hg pq v).2.2.2.2.2
  have he : t.group = (cv,pq) := Prod.ext rfl u.property
  have hl : t.shape.colLens = xs := YoungDiagram.colLens_ofColLens P.positive
  have ht (hn : Nontrivial (C.M.rep t.group (C.M.run false t)).V) :
      ∃ F, Path false t F ∧ Single (C.cycle (cv,pq) xs (C.M.run false t)) F := by
    have hu := (C.printed_live H t hn).orbit
    rwa [he,hl] at hu
  change C.M.run false t = w.val ↔ Profile.Tracks false t.signData _
  constructor
  · intro hx
    obtain ⟨F,hF,hs'⟩ := ht (by rw [hx,he]; exact w.property.1.2.1)
    rw [hx] at hs'
    rw [single_unique hs' hv]
    exact hF.tracks
  · intro hp
    have hroom := (Profile.printed_iff _).mp ⟨_,hp,fun _ hk ↦ hk.unique hp⟩
    obtain ⟨x,hx⟩ := (printed_fixed h hM (P := P) hg u).mpr hroom
    obtain ⟨F,hF,hs'⟩ := ht ((C.printed_iff H t).mpr hroom)
    have hF' := hF.tracks.unique hp
    rw [hF'] at hs'
    change x.val = C.M.run false t at hx
    rw [← hx] at hs' ⊢
    obtain ⟨e,he'⟩ := cycle_bijection h hM hP same hg
    exact congrArg Subtype.val (e.injective (((he' x (unitaryFixedEquiv _ _ v)).mp hs').trans
      ((he' w _).mp hv).symm))

end Data

end BMSZ.Theory.UnitaryLift
