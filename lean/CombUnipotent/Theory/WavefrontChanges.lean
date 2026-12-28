import CombUnipotent.Theory.WavefrontPictures

/-! # Transporting both cycle comparisons at a fixed real flag -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  (v : ILS.MarkedCycle)

/-- The two choices of sign are independent. The normalized sections
in the input have already been identified at their actual flag. -/
theorem change_comparisons (h : Setup s xs q)
    (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (a : ReadsAll (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2)) π (MYD.forget v))
    (b : ReadsAll (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) ρ (InducedWeak s xs q v))
    {E H : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [T2Space E]
    [ContinuousSMul ℂ E] [AddCommGroup H] [Module ℂ H] [TopologicalSpace H] [T2Space H]
    [ContinuousSMul ℂ H] {π' : A.G →* (E →L[ℂ] E)} {ρ' : U.G →* (H →L[ℂ] H)}
    (δ ε : Bool) (e : X ≃L[ℂ] E) (l : Y ≃L[ℂ] H)
    (he : ∀ g x, e (π g x) = choice A δ g • π' g (e x))
    (hl : ∀ g y, l (ρ g y) = choice U ε g • ρ' g (l y))
    {L : Layers A.V E} {M : Layers U.V H}
    (f : Layers.Good (A.native.paths (Z.phase k).source.finite) A.native.K.subtype π' L)
    (g : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ' M) :
    let J := model Z u (canonical Z u v f g)
    J.SchmidVilonen ∧ J.Barbasch :=
  canonical_comparisons Z u v f g h hv
    (a.determinant (Z.phase k).source f δ e he)
    (b.determinant (Z.phase i).target g ε l hl)

end WavefrontRow
end BMSZ.Theory
