import CombUnipotent.Analysis.IntegralFockDoubleMatrix
import CombUnipotent.Analysis.IntegralTenGroups

/-! # Standard matrix groups and genuine double covers in the induction interface -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Heisenberg RootDensity Symplectic Symplectic.Two
  Positive.ClassicalRoots MeasureTheory

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {M : C.MatrixModel H} {s : Signature}
  (X : Native.Extension G M s)
  (hf : (X.cover.proj.ker : Set G).Finite)

def ofNative (hf : (X.cover.proj.ker : Set G).Finite) : ClassicalGroup := by
  let _ : MeasurableSpace G := _root_.borel _
  have : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := _root_.borel _
  have : BorelSpace H := ⟨rfl⟩
  have : LocallyCompactSpace G := X.localG
  have : SecondCountableTopology G := X.count hf
  exact { sig := s, G := G, dg := Measure.haar, H := H, V := V,
          space := C, matrix := M, native := X }

theorem standard_of_matrix (h : Polar.Lie.Matched C s) (hn : M.Native) :
    ∃ S : ClassicalGroup, S.sig = s ∧ S.CoverData ∧ (S.native.cover.proj.ker : Set S.G).Finite := by
  let Y := Native.Extension.linear h hn
  have hf : (Y.cover.proj.ker : Set H).Finite := by
    change ((MonoidHom.id H).ker : Set H).Finite
    rw [MonoidHom.ker_id]
    exact Set.finite_singleton _
  by_cases hm : s.kind = .M
  · have : LocallyCompactSpace H := Y.localG
    obtain ⟨l,A,T,hT,hk⟩ := Y.symplectic_square hf hm
    let D := Y.above T.cover
    have he : D.cover.proj = T.proj := rfl
    have ht : (D.cover.proj.ker : Set T.double).Finite := by
      rw [he,T.ker]
      exact Set.toFinite _
    refine ⟨ofNative D ht,rfl,⟨fun he ↦ (he hm).elim,fun _ ↦ ?_⟩,ht⟩
    exact ⟨Y.doubleLine T hT hk Function.injective_id⟩
  exact ⟨ofNative Y hf,rfl,⟨fun _ ↦ Function.injective_id,fun h' ↦ (hm h').elim⟩,hf⟩

attribute [local instance] ClassicalSpace.realTopology

theorem standard_exists (s : Signature) :
    ∃ S : ClassicalGroup, S.sig = s ∧ S.CoverData ∧ (S.native.cover.proj.ker : Set S.G).Finite := by
  obtain ⟨X,hX⟩ := passive_exists s
  have := X.space.nativeModel_group
  have := X.space.nativeModel_t2
  exact standard_of_matrix hX X.space.nativeModel_native

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
