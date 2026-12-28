import CombUnipotent.Theory.WavefrontPointTransport

/-! # The two classical comparisons from a single choice of realization -/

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
  (p : Pair Z u π ρ)
  {E H : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup H] [Module ℂ H] [TopologicalSpace H]
  {π' : A.G →* (E →L[ℂ] E)} {ρ' : U.G →* (H →L[ℂ] H)}

/-- The two filtrations on the output actions are supplied by transport.
Only the chosen representative is queried for the classical results. -/
theorem transfer_comparisons [ContinuousSMul ℂ X] [ContinuousSMul ℂ Y]
    (a : Quadratic π π') (b : Quadratic ρ ρ')
    (sv : (model Z u p).SchmidVilonen) (ind : (model Z u p).Barbasch) :
    ∃ p' : Pair Z u π' ρ', p'.source = p.source ∧ p'.target = p.target ∧
      (model Z u p').SchmidVilonen ∧ (model Z u p').Barbasch := by
  obtain ⟨L,f,⟨e⟩⟩ := a.image (Z.phase k).source p.left
  obtain ⟨M,g,⟨l⟩⟩ := b.image (Z.phase i).target p.right
  have := Polarized.graded_noetherian p.left
  have := Polarized.graded_noetherian p.right
  have := Polarized.graded_noetherian f
  have := Polarized.graded_noetherian g
  let S := orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))
  let T := orbitRanks U.space (doubledOrbit s xs (q.1+q.2))
  have ht := row_type (F := Z.family) (k := k)
  refine ⟨⟨p.source,p.target,L,M,f,g⟩,rfl,rfl,⟨?_,?_⟩,?_⟩
  · exact point_transfer S ((flag u).adapted.row ht) (source_labels u) e p.source
      (Weak.source_table u p.source) sv.1
  · exact point_transfer T ht (target_labels u) l p.target
      (Weak.target_table u p.target) sv.2
  · intro _ h
    obtain ⟨hs,hc⟩ := ind () (bounded_transfer S e.symm h)
    exact ⟨bounded_transfer T l hs,hc⟩

end WavefrontRow
end BMSZ.Theory
