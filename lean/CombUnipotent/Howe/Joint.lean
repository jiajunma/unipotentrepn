import CombUnipotent.Analysis.NativeSmoothChains
import CombUnipotent.Analysis.NativePresentation
import CombUnipotent.Howe.Descent
import CombUnipotent.Howe.Zero

/-!
# Joint duality on the completed tensor of JAMS §10

The quantifiers on the two open surjections are those of the original
joint statement. The target actions can live on unrelated spaces. The
conclusion on the full lift is uniqueness of a maximal kernel, without
any nonvanishing assertion.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open Theory.GoodCoinvariant Theory.WavefrontRow.Incidence
open QuotientDual Symplectic
open BMSZ.Analysis.SectionTen.Moment.Layers (image_topology)

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}

/-- This step requires neither rapid generation nor length for the full lift. -/
theorem joint_of_open (h : P.smoothPair.OpenHowe) (a : CasselmanWallach P.source π)
    [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) : JointHowe P.ω π := by
  have := a.poly
  have := a.separated
  have sx : (Germs.action π).Simple := ⟨inferInstanceAs (Nontrivial E), s⟩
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
    exact h.unique (X := Germs.action π) (Y := Germs.action σ) (Z := Germs.action τ)
      a sx hy (JointMap.simple (P := P) j sy) hz (JointMap.simple (P := P) k sz)
      (JointMap.openJoint j) (JointMap.openJoint k)
  intro Y _ _ _ σ f p sy j k
  have := j.separated
  have := image_topology f j.openMap j.onto
  have hy := JointMap.smooth (P := P) j a
  have := hy.poly
  obtain ⟨c, he⟩ := h.one (X := Germs.action π) (Y := Germs.action σ) a sx hy
    (JointMap.simple (P := P) j sy) (JointMap.openJoint j) (JointMap.openJoint k)
  exact ⟨c, DFunLike.congr_fun he⟩

theorem CompactLayers.joint (D : P.CompactLayers) (a : CasselmanWallach P.source π)
    [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) : JointHowe P.ω π :=
  joint_of_open D.smoothDegrees.openHowe a s

theorem CompactLayers.kernel (D : P.CompactLayers) (a : CasselmanWallach P.source π)
    [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) :
    InductionStep.Howe (full P.ω π) :=
  full_howe (D.joint a s)

/-- The same zero-rank result for arbitrary Hausdorff open quotients. -/
theorem joint_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0) (a : CasselmanWallach P.source π)
    [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) : JointHowe P.ω π := by
  have h : Nonempty (Model P.dim ≃L[ℂ] ℂ) := by
    rw [P.dim_zero_iff.mpr hz]
    exact model_zero
  obtain ⟨u⟩ := h
  refine joint_of_open (Pair.Howe.openHowe (Pair.howe_of_line (v := u.symm 1) ?_)) a s
  intro w
  refine ⟨u w, ?_⟩
  change (w : Model P.dim) = u w • u.symm 1
  apply u.injective
  rw [map_smul, u.apply_symm_apply, smul_eq_mul, mul_one]

theorem kernel_zero (hz : S.sig.dim = 0 ∨ A.sig.dim = 0) (a : CasselmanWallach P.source π)
    [Nontrivial E] (s : Positive.Irreducible (fun g ↦ (π g).toLinearMap)) :
    InductionStep.Howe (full P.ω π) :=
  full_howe (joint_zero (P := P) hz a s)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
