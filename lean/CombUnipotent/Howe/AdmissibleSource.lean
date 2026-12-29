import CombUnipotent.Howe.Descent
import CombUnipotent.Howe.Harmonics

/-!
# The open joint theorem for a compact-admissible source

For the inductive use in §10 the preceding row supplies a complete
space with a good compact filtration. It need not be presented as an
object in a catalog. The compact source calculation uses only the
finite rank of compact averages, completeness and continuity on the
compact group. Smoothness of the targets descends from the oscillator.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Theory.WavefrontRow.Incidence
open BMSZ.Howe QuotientDual Symplectic
open BMSZ.Analysis.SectionTen.Moment.Layers (image_topology)
attribute [local instance] dk_compact dk_count dk_open dk_finite dk_inv dk_right Two.model_poly

variable {S A : ClassicalGroup} {E Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

structure CompactSource (A : ClassicalGroup) (π : A.G →* (E →L[ℂ] E)) : Prop where
  poly : PolynormableSpace ℂ E
  count : FirstCountableTopology E
  separated : T2Space E
  complete : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)
  strong : ∀ x, Continuous fun k : A.native.K ↦ π (k.val)⁻¹ x
  finite : Admissible A.dk A.native.K.subtype π

namespace SchrödingerPair

def averagingPair (P : SchrödingerPair S A) : Pair where
  source := ⟨A.G,{X | CompactSource A (operators X)}⟩
  target := P.smoothPair.target
  W := P.howePair.W

variable {P : SchrödingerPair S A} {N : Submodule ℂ (Model P.dim)} {C : P.howePair.Column N}

def averagingColumn (C : P.howePair.Column N) : P.averagingPair.Column N :=
  ⟨C.v,C.p,C.q,C.left,C.right,C.targetCyclic,C.sourceCyclic⟩

theorem CompactColumn.averaging (h : P.CompactColumn C) : (averagingColumn C).Admissible := by
  refine ⟨fun X hx ↦ ?_,fun _ hy ↦ h.target hy⟩
  change Action A.G at X
  change CompactSource A (operators X) at hx
  obtain ⟨κ, hκ, hf, hm⟩ := h.1
  have := hx.poly
  have := hx.count
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  have := hx.complete
  obtain ⟨T,ht,he⟩ := compact_average_finite A.dk (π := operators X)
    (i := A.native.K.subtype) hκ hf hx.strong hx.finite
  refine ⟨T.toLinearMap, ht, fun x w ↦ ?_⟩
  exact orbit_pair (κ := κ) (μ := A.dk) (fun k : A.native.K ↦ k.val)
    (fun g ↦ X.act g⁻¹ x) (fun g ↦ (P.ω.atPoint (1,g)).op w) (he x) (hm w)

def CompactLayers.averagingDegrees (D : P.CompactLayers) : P.averagingPair.DegreeSpaces where
  piece := D.piece
  total := D.total
  columns d := (D.columns d).trans (Submodule.topologicalClosure_mono
    (sup_le_sup_left (Submodule.span_mono (by
      rintro _ ⟨C,h,rfl⟩
      exact ⟨averagingColumn C,h.averaging,rfl⟩)) _))

variable {π : A.G →* (E →L[ℂ] E)} {σ : S.G →* (Y →L[ℂ] Y)}
  {f : CompletedTensor E (Model P.dim) →L[ℂ] Y}

theorem JointMap.target_smooth (j : P.JointMap π σ f) (a : CompactSource A π) :
    SmoothModerate S σ := by
  have := a.poly
  have := a.count
  have := j.separated
  obtain ⟨q,ho,hs,_,he⟩ := j.factors
  exact (P.full_smooth π).image q ho hs he

def JointMap.averaging [ContinuousSMul ℂ E] [T2Space E] [ContinuousSMul ℂ Y] [T2Space Y]
    (j : P.JointMap π σ f) :
    P.averagingPair.OpenJoint (Germs.action π) (Germs.action σ) :=
  ⟨f,j.onto,j.openMap,(JointMap.openJoint j).equivariant⟩

/-- Open joint maps are compared for every simple compact-admissible
source in a Fréchet space, without a smoothness assumption on that source. -/
theorem admissible_joint (P : SchrödingerPair S A) (a : CompactSource A π)
    [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) : JointHowe P.ω π := by
  obtain ⟨D⟩ := P.compact_layers
  have h := D.averagingDegrees.openHowe
  have := a.poly
  have := a.separated
  have sx : (Germs.action π).Simple := ⟨inferInstanceAs (Nontrivial E),s⟩
  constructor
  · intro U V _ _ _ _ _ _ ρ τ f g su sv j k
    have := j.separated
    have := k.separated
    have := image_topology f j.openMap j.onto
    have := image_topology g k.openMap k.onto
    have hu := JointMap.target_smooth (P := P) j a
    have hv := JointMap.target_smooth (P := P) k a
    have := hu.poly
    have := hv.poly
    exact h.unique (X := Germs.action π) (Y := Germs.action ρ) (Z := Germs.action τ)
      a sx hu (JointMap.simple (P := P) j su) hv (JointMap.simple (P := P) k sv)
      (JointMap.averaging j) (JointMap.averaging k)
  intro U _ _ _ ρ f g su j k
  have := j.separated
  have := image_topology f j.openMap j.onto
  have hu := JointMap.target_smooth (P := P) j a
  have := hu.poly
  obtain ⟨c,he⟩ := h.one (X := Germs.action π) (Y := Germs.action ρ) a sx hu
    (JointMap.simple (P := P) j su) (JointMap.averaging j) (JointMap.averaging k)
  exact ⟨c,DFunLike.congr_fun he⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
