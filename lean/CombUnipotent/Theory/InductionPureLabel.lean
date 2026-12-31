import CombUnipotent.Theory.FineLabels

/-! # Recovering the first map of (9.5) by compact multiplicities and counting -/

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
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}

/-- Ordinary character coordinates, together with the count and
fine types of the bad factor. Multiple wavefront orbits are allowed. -/
structure Pure (b : BadModel D h L) (e : EvaluationData q) where
  gl : L.model.U → e.X
  occ : L.model.U → P.U →₀ ℕ
  effective : ∀ x i, P.b.irr.repr (e.first (gl x)) i = (occ x i : ℂ)
  detector : FinePacket b occ

namespace Pure
variable {b : BadModel D h L} (p : Pure b e)

def label (x : L.model.U) : P.U := (p.detector.hit x).val

theorem single (x : L.model.U) :
    ∃ i, p.occ x = PacketWeight.atom i ∧ p.detector.degree i = 1 :=
  ⟨p.label x,p.detector.single x,p.detector.degree_one x⟩

theorem multiplicity (x : L.model.U) :
    p.occ x = PacketWeight.atom (p.label x) := p.detector.single x

theorem image (x : L.model.U) : e.first (p.gl x) = P.b.irr (p.label x) := by
  apply P.b.irr.repr.injective
  ext i
  rw [p.effective,p.multiplicity,Module.Basis.repr_self,PacketWeight.atom]
  simp [Finsupp.single_apply]

omit hATranslation hAFiltration hAFamilies hACartans hVogan in
theorem factor : b.Factor p.label := p.detector.factors

theorem injective : Function.Injective p.label := (b.first p.factor).injective

end Pure

end Langlands

end BMSZ.Theory
