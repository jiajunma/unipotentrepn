import CombUnipotent.Howe.CompactExtension
import CombUnipotent.Howe.RealCompactLift
import CombUnipotent.Howe.SmoothCoordinates
import CombUnipotent.Analysis.ThetaAlgebraicAverage
import CombUnipotent.Analysis.NativeAscending

/-!
# The two complex compact actions on compact-finite vectors

All algebraic scalar tests are continuous on each finite-dimensional
orbit span. This passes from the given strong action to rational
continuation without assuming a single central character.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open Analysis.StarExact.Decay Analysis.QuotientDual
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot ClassicalGroup
open scoped TensorProduct

variable {S A : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

open Analysis MeasureTheory HarishChandra PolynomialImage
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {π : S.G →* (E →L[ℂ] E)}

def finiteCompact (S : ClassicalGroup) (π : S.G →* (E →L[ℂ] E)) :
    S.native.K →* Module.End ℂ (FinitePart S π) :=
  restrictAction (action S.native.K.subtype π) (FinitePart S π)
    HarishChandra.compact_stable

theorem finiteCompact_apply (k : S.native.K) (x : FinitePart S π) :
    (finiteCompact S π k x).val = π k.val x.val := rfl

theorem finiteCompact_orbit (x : FinitePart S π) :
    FiniteDimensional ℂ (orbit (finiteCompact S π) x) := by
  let U := orbit (action S.native.K.subtype π) x.val
  let T := orbit (finiteCompact S π) x
  have : FiniteDimensional ℂ U := x.prop
  have h : T ≤ U.comap (FinitePart S π).subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact mem_orbit (action S.native.K.subtype π) k x.val
  exact FiniteDimensional.of_injective
    (((FinitePart S π).subtype.comp T.subtype).codRestrict U fun z ↦ h z.prop)
    (by
      intro u v e
      have he : u.val.val = v.val.val := congrArg (fun y : U ↦ y.val) e
      exact Subtype.ext (Subtype.ext he))

theorem finiteCompact_weak (h : SmoothModerate S π) : weakContinuous (finiteCompact S π) := by
  have := h.poly
  have := h.separated
  have := separating (X := E)
  intro x f
  let U := orbit (action S.native.K.subtype π) x.val
  have : FiniteDimensional ℂ U := x.prop
  obtain ⟨D,hD⟩ := f.exists_extend (p := FinitePart S π)
  obtain ⟨L,hL⟩ := continuous_test U D
  apply (L.continuous.comp ((h.strong x.val).comp continuous_subtypeVal)).congr
  intro k
  exact (hL _ (mem_orbit (action S.native.K.subtype π) k x.val)).trans
    (DFunLike.congr_fun hD (finiteCompact S π k x))

theorem finite_compact_extension {n : ℤ} (d : S.CoverData)
    (hs : ClassicalCover (cover S.space S.sig.kind n))
    (c : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
    (h : SmoothModerate S π) :
    ∃! q : ClassicalLift.Points S →* Module.End ℂ (FinitePart S π),
      Rational (cover S.space S.sig.kind n) q ∧
      ∀ k : S.native.K, q (ClassicalLift.compactLift d.standard.line k) = finiteCompact S π k :=
  compact_extension S.dk c hs (ClassicalLift.compactLift_injective d) (lift_onto d n)
    (finiteCompact S π) (finiteCompact_weak h) finiteCompact_orbit

end BMSZ.AC
