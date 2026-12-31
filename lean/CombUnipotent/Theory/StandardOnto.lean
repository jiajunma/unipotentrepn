import CombUnipotent.Theory.StandardOutput

/-! # Exhaustion by the actual family before choosing output coordinates -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation Module CharacterSpace
open scoped TensorProduct
namespace Langlands
variable {D : LocalData} [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {P : WallProduct} {q : Standards P}
    {G M J N : Type} [Group G] [Group M] [Group N]
    {r : SmallStandards D q J M G}
variable {xs : DualPart} {s : Kind} {z : Signs} {h : DualOrbit xs (root s)}
    {T T' : Tower} {C : Charts T} {C' : Charts T'} {L : A.Linear}
    {u : AmbientInduction D C h z L} {a : PureSections C' u.bad r}
    {X : CharacterSpace (T.G s (reduced xs s z))} {B : X.Block P.R}
    {m : OrdinaryStandards r N (T.G s z)}

namespace OrdinaryStandards
namespace Family
variable (v : Family u a m B) (len : r.p.target.category.FiniteLength)

variable (e : u.Tested) (hf : Fits xs s z)
    (hc : Connected D (C.Unip xs s z) xs s z .I)
    (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)

include hc hr hf in
theorem bijective : Function.Bijective (v.output len e) := by
  have := hc.finite
  have := hr.finite
  have : Finite L.model.U := Finite.of_equiv _ u.bad.gl.symm
  have c : Factorization h z (v.output len e) :=
    ⟨⟨_,id,v.output len e,Function.injective_id,(v.output len e).injective,fun _ _ ↦ rfl⟩,
      Nat.card_congr u.bad.gl,hr.residual h.good,hc.paths h⟩
  exact c.bijective hf

include v len e hc hr hf in
theorem whole : m.target.Within D C xs where
  registered := m.tgt
  closed := v.closed
  member := v.ambient
  span a := by
    obtain ⟨t,rfl⟩ := (v.bijective len e hf hc hr).surjective a
    refine ⟨Finsupp.single (v.label len t) 1,?_⟩
    rw [m.target.single,one_smul]
    exact (trace_match m.tgt v.closed (v.ambient _ (u.cw t)) (m.target.member _)
      (v.identifies len t)).symm

end Family
end OrdinaryStandards
end Langlands

end BMSZ.Theory
