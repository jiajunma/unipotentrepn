import CombUnipotent.Theory.SiegelFourierProjection

/-! # Continuity on finite-dimensional subspaces of actual scalar sections -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open Moment.Fock

variable {K X : Type} [TopologicalSpace K] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]

theorem finite_map (f : K → X) (S : Submodule ℂ X) [FiniteDimensional ℂ S]
    (hs : ∀ k, f k ∈ S) (j : X →ₗ[ℂ] C(K,ℂ)) (hj : Function.Injective j)
    (hc : Continuous (fun k ↦ j (f k))) : FiniteMap f := by
  let f' : K → S := fun k ↦ ⟨_,hs k⟩
  let j' : S →ₗ[ℂ] C(K,ℂ) := j.comp S.subtype
  have he : Function.Injective j' := hj.comp Subtype.val_injective
  have hi := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr he)
  have ht : Continuous f' := hi.isEmbedding.continuous_iff.mpr hc
  apply FiniteMap.of_finite S hs
  intro L
  exact (L.comp S.subtype).continuous_of_finiteDimensional.comp ht

open Family Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
open MeasureTheory Diagonal.Forms Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R} (B : ScalarSection u ψ L)
variable (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)

variable (D : SiegelRankOne.Compact R L.τ)
include B

theorem orbit (x : D.V) : FiniteMap (fun a ↦ D.alg.act a x) := by
  let S := Submodule.span ℂ (Set.range fun a ↦ D.alg.act a x)
  let T := Submodule.span ℂ (Set.range fun a ↦ L.τ (R.native.K.subtype a) x.val)
  have : FiniteDimensional ℂ T := (D.finite x.val).mp x.prop
  have he : S ≤ T.comap D.V.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change (D.alg.act a x).val ∈ T
    rw [D.compact]
    exact Submodule.subset_span (Set.mem_range_self a)
  let e : S →ₗ[ℂ] T := (D.V.subtype.comp S.subtype).codRestrict T (fun y ↦ he y.prop)
  have : FiniteDimensional ℂ S := Module.Finite.of_injective e
    (fun y z h ↦ Subtype.ext (Subtype.ext (congrArg (fun t : T ↦ t.val) h)))
  apply finite_map _ S (fun a ↦ Submodule.subset_span (Set.mem_range_self a))
    (B.compact.toLinearMap.comp D.V.subtype) (B.inj.comp Subtype.val_injective)
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun t : R.native.K × R.native.K ↦ B.compact (D.alg.act t.1 x).val t.2)
  simp_rw [D.compact,translate]
  exact (B.compact x.val).continuous.comp (continuous_snd.mul continuous_fst)

end BMSZ.Theory.SiegelFourier
