import CombUnipotent.Homogeneous.GenuineBundle
import CombUnipotent.Homogeneous.HalfCharacter

/-! # The infinitesimal stabilizer condition with the trace of the adjoint representation -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Stabilizer.groupAt s O i →* Module.End ℂ X}
  {τ : Stabilizer.groupAt s O i →* Module.End ℂ Y}

def curveAt {p : Module.End ℂ V} {k : ℂ → G}
    (s : Cover G C) (O : OrbitRanks V xs) (i : O.points)
    (h : LiftedCurve s (O.matrix i) p k) (z : ℂ) : Stabilizer.groupAt s O i :=
  ⟨k z,s.compact _,h.central z⟩

/-- All matrix coefficients of the derivative on the fibre are those of
one half of the trace of the stabilizer adjoint action times the identity. -/
def HalfTrace (s : Cover G C) (O : OrbitRanks V xs) (i : O.points)
    (ρ : Stabilizer.groupAt s O i →* Module.End ℂ X) : Prop :=
  ∀ p ∈ central C (O.matrix i), ∀ k (h : LiftedCurve s (O.matrix i) p k),
    ∀ v : X, ∀ l : Module.Dual ℂ X,
      HasDerivAt (fun z ↦ l (ρ (curveAt s O i h z) v))
        ((tr (ad p) (central C (O.matrix i)) / 2) * l v) 0

theorem HalfTrace.of_equiv (h : HalfTrace s O i ρ) (e : X ≃ₗ[ℂ] Y)
    (he : ∀ g v, e (ρ g v) = τ g (e v)) : HalfTrace s O i τ := by
  intro p hp k hk w l
  obtain ⟨v,rfl⟩ := e.surjective w
  simp_rw [← he]
  exact h p hp k hk v (l ∘ₗ e.toLinearMap)

theorem HalfTrace.equiv_iff (e : X ≃ₗ[ℂ] Y) (he : ∀ g v, e (ρ g v) = τ g (e v)) :
    HalfTrace s O i ρ ↔ HalfTrace s O i τ := by
  refine ⟨fun h ↦ h.of_equiv e he,fun h ↦ h.of_equiv e.symm ?_⟩
  intro g w
  apply e.injective
  rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply]

def AdmissibleFibre (s : Cover G C) (O : OrbitRanks V xs) (i : O.points)
    (ρ : Stabilizer.groupAt s O i →* Module.End ℂ X) : Prop :=
  SimpleFibre ρ ∧ GenuineFibre s O i ρ ∧ HalfTrace s O i ρ

theorem AdmissibleFibre.equiv_iff (e : X ≃ₗ[ℂ] Y) (he : ∀ g v, e (ρ g v) = τ g (e v)) :
    AdmissibleFibre s O i ρ ↔ AdmissibleFibre s O i τ :=
  and_congr (SimpleFibre.equiv_iff e he)
    (and_congr (GenuineFibre.equiv_iff e he) (HalfTrace.equiv_iff e he))

end BMSZ.Homogeneous
