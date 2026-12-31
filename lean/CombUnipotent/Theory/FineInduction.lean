import CombUnipotent.Theory.FinePrincipal
import CombUnipotent.Theory.BadGroupCount
import CombUnipotent.Theory.InductionSmallTransfer
import CombUnipotent.Theory.InductionPureLabel

/-! # Recover the actual irreducible character of the pure bad parabolic model -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation
open scoped TensorProduct

namespace Langlands
variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {b : BadModel D h L} {I : Type} {w : L.model.U → I →₀ ℕ}
    {G M J : Type} [Group G] [Group M]
    {r : SmallStandards D q J M G}
open CharacterSpace

/-- The ambient representations used to test pure induction.
No irreducibility of the pure inductions is required.
Vogan's fine subquotient is read in the full principal series. -/
structure PureInduction (b : BadModel D h L) (r : SmallStandards D q J M G) where
  tag : L.model.U ↪ J
  ind : L.model.U → Action G
  ordinary : ∀ x, (r.linear.π (tag x),ind x) ∈ r.p.models
  packet : Set P.U
  connected : Connected D packet (BadGroup.rows xs s) (BadGroup.kind s)
    (BadGroup.sign xs s) .I
  series : ∀ x, ∃ m, r.p.target.Filtration r.bad.π (ind x) m ∧
    ∀ i ∈ m.support, i ∈ packet
  compact : FineExterior.Family r.p.target
  pictures : ∀ x, FineExterior.Model (ind x) compact
  principal : quaternionic s ∨ ∃ B : SplitX s (nb xs s), B ∈ D.splitCartans _ _ ∧
    ∃ view : P.U → B.target, ∀ t, ∃ v : Principal compact r.bad (ind (L.parameter t)),
      ∃ j, v.carries j ∧ view j = B.X (SplitX.parameter h (Equiv.cast b.source t))

namespace PureInduction
variable (a : PureInduction b r)

omit hRegularCharacters hFamilyOrder hGeometricCut hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
theorem multiplicity (x : L.model.U) :
    a.compact.Admissible (a.ind x) ∧ a.compact.degree (a.ind x) = 1 :=
  (a.pictures x).one

def occ (x : L.model.U) := (a.series x).choose

omit hRegularCharacters hFamilyOrder hGeometricCut hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
theorem filtration (x : L.model.U) :
    r.p.target.Filtration r.bad.π (a.ind x) (a.occ x) :=
  (a.series x).choose_spec.1

def detector : FinePacket b a.occ where
  packet := a.packet
  finite := a.connected.finite
  upper := BadGroup.upper h a.connected
  lands x := (a.series x).choose_spec.2
  degree i := a.compact.degree (r.bad.π i)
  mass x := (a.compact.formula (a.filtration x) (a.multiplicity x).1).symm.trans
    (a.multiplicity x).2
  fine := by
    rcases a.principal with hq|⟨B,hB,v,t⟩
    · exact Or.inl hq
    refine Or.inr ⟨B,hB,v,?_⟩
    intro p i hi hd
    obtain ⟨u,j,hj,he⟩ := t p
    rw [u.unique (u.quotient_carries r.tgt (a.filtration _) hi hd) hj]
    exact he

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem coordinates (x : L.model.U) :
    P.b.irr.repr (r.transfer (Finsupp.single (a.tag x) 1)) = complexify (a.occ x) := by
  apply r.bad.injective r.tgt
  rw [← r.first_eq,r.linear.single,one_smul,
    Parabolic.transfer_trace r.registered (a.ordinary x)]
  exact (a.filtration x).character r.tgt

def pure : Pure b r.small.extend where
  gl x := Finsupp.single (a.tag x) 1
  occ := a.occ
  effective x i := DFunLike.congr_fun (a.coordinates x) i
  detector := a.detector

end PureInduction
end Langlands

end BMSZ.Theory
