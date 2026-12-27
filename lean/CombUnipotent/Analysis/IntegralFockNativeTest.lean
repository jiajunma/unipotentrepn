import CombUnipotent.Analysis.IntegralFockWordTest

/-! # Testing the canonical multipliers on the two native groups -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Canonical.Action
open Kernel Topology

variable {G : Type*} [Group G] [TopologicalSpace G] {l : ℕ}
  (A : Canonical.Action G l) {K : Subgroup G} (j : K) (χ : G → ℂ)

/-- A test with no phase or lift to choose on noncompact elements. -/
def CompactTest : Prop :=
  ContinuousOn χ (K : Set G) ∧ (∀ g ∈ K, ‖χ g‖ = 1) ∧ A.ProductTest j χ

theorem test_iff [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SigmaCompactSpace G] [CompactSpace K]
    (hk : ∀ g ∈ K, (A.lift g).UnitaryFrame) (hs : Function.Surjective (word j)) :
    (∃ u : A.Split, ∀ g ∈ K, (u.z g : ℂ) = χ g) ↔ A.CompactTest j χ := by
  constructor
  · rintro ⟨u,he⟩
    refine ⟨(continuous_subtypeVal.comp u.cont).continuousOn.congr
      (fun g hg ↦ (he g hg).symm),fun g hg ↦ ?_,?_⟩
    · rw [← he _ hg,Circle.norm_coe]
    intro p q r e
    rw [A.read_split j χ hk u he,A.read_split j χ hk u he,A.read_split j χ hk u he,
      e,u.mul,Circle.coe_mul,Circle.coe_mul]
  rintro ⟨hc,hn,ht⟩
  exact A.test_split j χ hk hs hc hn ht

end BMSZ.Analysis.Heisenberg.Canonical.Action

namespace BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
open Heisenberg RootDensity Symplectic

variable {G K : Type*} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel K} {a : Signature}
  (X : Extension G M a) {l : ℕ}

def inverterLift : Kernel.compact X.defining.data.rep :=
  ⟨(X.defining_surj C.inverter).choose,by
    change (X.defining.data.rep _).val ∈ C.compactGroup
    rw [(X.defining_surj C.inverter).choose_spec]
    exact C.inverter_compact⟩

variable [IsTopologicalGroup G]

include X in
theorem sigma_native : SigmaCompactSpace G := by
  let I := Fin (Module.finrank ℂ V)
  have : SigmaCompactSpace (Matrix I I ℂ) := by
    change SigmaCompactSpace (I → I → ℂ)
    infer_instance
  have : SigmaCompactSpace K := X.native.embedding.sigmaCompactSpace
  apply isSigmaCompact_univ_iff.mp
  refine ⟨fun n ↦ X.cover.proj ⁻¹' compactCovering K n,
      fun n ↦ X.cover.proper.isCompact_preimage (isCompact_compactCovering K n),?_⟩
  rw [← Set.preimage_iUnion,iUnion_compactCovering,Set.preimage_univ]

theorem split_test [LocallyCompactSpace G] [T2Space G] (A : Canonical.Action G l)
    (hk : ∀ g ∈ Kernel.compact X.defining.data.rep, (A.lift g).UnitaryFrame)
    (χ : G → ℂ) :
    (∃ u : A.Split, ∀ g ∈ Kernel.compact X.defining.data.rep, (u.z g : ℂ) = χ g) ↔
      A.CompactTest X.inverterLift χ := by
  have : SigmaCompactSpace G := X.sigma_native
  have : CompactSpace (Kernel.compact X.defining.data.rep) := X.compact
  exact A.test_iff X.inverterLift χ hk (Canonical.Action.word_surjective _ X.defining_surj _
    (X.defining_surj C.inverter).choose_spec)

end BMSZ.Analysis.Positive.ClassicalRoots.Native.Extension
