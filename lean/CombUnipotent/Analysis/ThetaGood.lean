import CombUnipotent.Analysis.ThetaTensor
import CombUnipotent.Analysis.ThetaChains
import CombUnipotent.Analysis.NativeSmooth

/-!
# Good filtration and admissibility of the full smooth theta lift

The input may be reducible, may have both covering characters and may
vanish. There is no dimension, convergence or positivity hypothesis.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open BMSZ.Analysis.SectionTen.Moment Symplectic Heisenberg QuotientDual
open StarExact.Decay HarishChandra
attribute [local instance] dk_compact dk_count dk_right dk_inv dk_finite dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}

/-- The actual Hausdorff quotient of the completed tensor product has
a good filtration on all its compact finite vectors. -/
theorem full_good (a : CasselmanWallach P.source π) :
    ∃ L, Layers.Good (S.native.paths P.target.finite) S.native.K.subtype (full P.ω π) L := by
  have := a.poly
  have := a.separated
  have := a.count
  obtain ⟨z⟩ := deck_exists P.source
  obtain ⟨ρ,s,b,h,hs,hp⟩ := P.deck_reduction z a
  have := b.separated
  have := b.poly
  have := b.count
  obtain ⟨F,g⟩ := P.good_compatible b h
  obtain ⟨q,hq,he⟩ := P.full_surjection z s hs (P.deckAverage π z).ker.mkQL hp
  have ha := (P.full_smooth ρ).admits
  have := ha.separated
  have := (P.full_smooth π).separated
  have := separating (X := CompletedTensor E (Model P.dim) ⧸ Positive.Target.rel π (Symplectic.source P.ω))
  have := separating (X := CompletedTensor (E ⧸ (P.deckAverage π z).ker)
    (Model P.dim) ⧸ Positive.Target.rel ρ (Symplectic.source P.ω))
  obtain ⟨L,l,_⟩ := g.image (r := full P.ω π) ha.strong ha.average q hq he
  exact ⟨L,l⟩

theorem full_admissible_of_good (a : CasselmanWallach P.source π) :
    Admissible S.dk S.native.K.subtype (full P.ω π) := by
  obtain ⟨_, g⟩ := P.full_good a
  have := a.poly
  have := a.count
  have h := P.full_smooth π
  have := h.poly
  have := h.count
  have := h.separated
  exact InductionStep.admissible h.complete h.admits.strong
    (g.countableTypes.irreducible h.complete)

theorem full_ascending_of_good (a : CasselmanWallach P.source π) :
    ∃ D : Differential (S.native.paths P.target.finite) (full P.ω π),
      HarishChandra.Stable (π := full P.ω π) S.native.K.subtype D
        (finiteSpace S.native.K.subtype (full P.ω π)) ∧
      WellFounded ((· > ·) : Parts (π := full P.ω π) S.native.K.subtype D → _ → Prop) := by
  obtain ⟨_, g⟩ := P.full_good a
  exact Theta.chains (d := P.target) g

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
