import CombUnipotent.Howe.VacuumContinuous
import CombUnipotent.Howe.Head

/-!
# The full lift of a source with the compact vacuum type

Use the actual topology of the two open images. The graph extends
from the oscillator tensor to its completion by continuity.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory Theory.GoodCoinvariant Theory.InducedUnitary Theory.WavefrontRow.Incidence
open QuotientDual Symplectic
open BMSZ.Analysis.SectionTen.Moment.Layers (image_topology)

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}

section Open
variable {X : Action A.G} {Y Z : Action S.G} (m : P.HasVacuumType (operators X))
  (hx : CasselmanWallach P.source (operators X)) (sx : X.Simple)
  (hy : SmoothModerate S (operators Y)) (sy : Y.Simple)

include m hx sx hy sy

theorem HasVacuumType.open_compare (hz : SmoothModerate S (operators Z)) (sz : Z.Simple)
    (b : P.smoothPair.OpenJoint X Y) (a : P.smoothPair.OpenJoint X Z) :
    ∃ e : Y.V ≃L[ℂ] Z.V, (∀ k y, e (Y.act k y) = Z.act k (e y)) ∧
      ∀ v, e (b.map v) = a.map v := by
  obtain ⟨R,hR⟩ := m.targets hx sx hy hz b.restrict a.restrict (b.nonzero sy) (a.nonzero sz)
  have h (v) : (b.map v,a.map v) ∈ R.space := by
    refine CompletedTensor.induct v (R.closed.preimage
      (b.map.continuous.prodMk a.map.continuous)) hR ?_
    intro x y hx' hy'
    change (b.map (x+y),a.map (x+y)) ∈ R.space
    rw [map_add,map_add]
    exact R.space.add_mem hx' hy'
  obtain ⟨e,he,ht⟩ := R.of_open_maps sy sz b.map a.map b.map.continuous a.map.continuous
    b.openMap a.openMap b.onto a.onto h
  exact ⟨e,he,fun v ↦ ht _ _ (h v)⟩

theorem HasVacuumType.open_proportional (b a : P.smoothPair.OpenJoint X Y) :
    ∃ c : ℂ, a.map = c • b.map := by
  obtain ⟨c,hc⟩ := m.multiplicity hx sx hy sy b.restrict a.restrict (b.nonzero sy)
  exact ⟨c,CompletedTensor.ext _ _ hc⟩

end Open

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}
  (m : P.HasVacuumType π) (a : CasselmanWallach P.source π)
  (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap))

include m a s

theorem HasVacuumType.joint : JointHowe P.ω π := by
  have := a.poly
  have := a.separated
  have := nontrivial_of_ne _ _ (Classical.choose_spec m).1
  have sx : (Germs.action π).Simple := ⟨inferInstanceAs (Nontrivial E),s⟩
  have hm : P.HasVacuumType (operators (Germs.action π)) := m
  constructor
  · intro Y Z _ _ _ _ _ _ σ τ f p sy sz j k
    have := j.separated
    have := k.separated
    have := image_topology f j.openMap j.onto
    have := image_topology p k.openMap k.onto
    have hy := JointMap.smooth (P := P) j a
    have hz := JointMap.smooth (P := P) k a
    have := hy.poly
    have := hz.poly
    obtain ⟨e,he,_⟩ := HasVacuumType.open_compare (X := Germs.action π)
      (Y := Germs.action σ) (Z := Germs.action τ) hm a sx hy (JointMap.simple (P := P) j sy)
      hz (JointMap.simple (P := P) k sz) (JointMap.openJoint j) (JointMap.openJoint k)
    exact ⟨e,he⟩
  intro Y _ _ _ σ f p sy j k
  have := j.separated
  have := image_topology f j.openMap j.onto
  have hy := JointMap.smooth (P := P) j a
  have := hy.poly
  obtain ⟨c,he⟩ := HasVacuumType.open_proportional (X := Germs.action π)
    (Y := Germs.action σ) hm a sx hy (JointMap.simple (P := P) j sy)
    (JointMap.openJoint j) (JointMap.openJoint k)
  exact ⟨c,DFunLike.congr_fun he⟩

/-- The nonzero full lift has a unique maximal proper closed subrepresentation. -/
theorem HasVacuumType.head [Nontrivial (LiftSpace P.ω π)] :
    ∃! M : Invariant (full P.ω π), MaximalIn (whole (full P.ω π)) M := by
  have := nontrivial_of_ne _ _ (Classical.choose_spec m).1
  exact head_of_joint (m.joint a s) (P.full_casselmanWallach a)

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] {σ : S.G →* (Y →L[ℂ] Y)}
  {q : CompletedTensor E (Model P.dim) →L[ℂ] Y} {B : Positive.Form Y}

theorem HasVacuumType.positive (j : P.JointMap π σ q)
    (b : Positive.UnitaryForm (fun g ↦ σ g) B) :
    Positive.Irreducible (fun g ↦ (σ g).toLinearMap) := by
  have := nontrivial_of_ne _ _ (Classical.choose_spec m).1
  exact positive_of_joint (m.joint a s) j (j.category a) b

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
