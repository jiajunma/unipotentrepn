import CombUnipotent.Theory.JAMSPacket
import CombUnipotent.Theory.JAMSUnitaryKernel
import CombUnipotent.Analysis.IntegralFockDoubleFinite

/-! # The actual identity fibers of the two covering projections -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.Symplectic.Two BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit

theorem native_projection_kernel_iff (s : Signature) (g : (standardGroup s).G) :
    (standardGroup s).native.defining.data.rep g = 1 ↔ (standardGroup s).native.cover.proj g = 1
      := by
  let S := standardGroup s
  change S.matrix.rep (S.native.cover.proj g) = 1 ↔ S.native.cover.proj g = 1
  constructor
  · intro h
    exact S.matrix.rep.injective (h.trans (map_one S.matrix.rep).symm)
  · intro h
    rw [h, map_one]

theorem unitary_sign_ne (z : Signs) :
    TypeAPacket.centerSign z ≠ 1 := by
  intro h
  have h' := congrArg (UnitaryFock.Covariant.Signature.scalar (true, z)) h
  rw [TypeAPacket.phase, map_one] at h'
  norm_num at h'

theorem unitary_projection_deck {z : Signs} (g : Unitary true z) :
    UnitaryFock.Covariant.Signature.projection (true,z) g = 1 ↔ g = 1 ∨ g =
      TypeAPacket.centerSign z := by
  rw [← UnitaryFock.Opposition.forget_kernel (g := (true, z)) g]
  exact TypeAPacket.kernel_eq (MulEquiv.refl (Unitary true z)) g

theorem metaplectic_sign_exists {s : Signature} (hm : s.kind = .M) :
    ∃ z : (standardGroup s).G, (standardGroup s).native.defining.data.rep z = 1 ∧ z ≠ 1 := by
  have hs : (standardGroup s).sig.kind = .M := by
    rw [standardGroup_sig, hm]
  obtain ⟨d⟩ := (standardGroup_cover s).square hs
  let w : CompactLine.cover (standardGroup s).space :=
    ⟨(1, -1), (standardGroup s).space.compactGroup.one_mem, by
      change (↑(-1 : ℂˣ) : ℂ) ^ 2 =
        LinearMap.det (BMSZ.Analysis.Symplectic.OrthogonalSum.positive
          (standardGroup s).space 1)
      simp [CompactLine.positive_one]⟩
  obtain ⟨k, hk⟩ := d.equiv.surjective w
  refine ⟨k.val, ?_, ?_⟩
  · exact (d.over k).symm.trans
      (congrArg (fun t : CompactLine.cover (standardGroup s).space ↦ t.val.1) hk)
  · intro h
    have hk1 : k = 1 := Subtype.ext h
    rw [hk1, map_one] at hk
    have hval := congrArg
      (fun t : CompactLine.cover (standardGroup s).space ↦ t.val.2.val) hk.symm
    change (↑(-1 : ℂˣ) : ℂ) = (↑(1 : ℂˣ) : ℂ) at hval
    norm_num at hval

end BMSZ.Theory.Paper.JAMS.Family
