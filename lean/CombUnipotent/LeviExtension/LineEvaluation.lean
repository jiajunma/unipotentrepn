import CombUnipotent.LeviExtension.LatticeAxis
import CombUnipotent.LeviExtension.LiftCompact
import CombUnipotent.LeviExtension.ColumnExtraction

/-! # Evaluation of the compact family on the localized line -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}
open Columns CompactLift

/-- Coefficient evaluation with its two action identities. The compact
and Lie actions on the target commute with the local ring. -/
structure LocalEvaluation [Module Scalars X] (M : HC s X) (Y : Type)
    [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y] where
  ρ : G →* End Plane Y
  D : Q.g →ₗ[ℂ] End Plane Y
  e : Y →ₗ[ℂ] X
  coeff : ∀ (p : Plane) y, e (p • y) = coeffMap (atFibre p) • e y
  compact : ∀ g y, e (ρ g y) = M.K g (e y)
  lie : ∀ a y, e (D a y) = M.D a (e y)
  scalarK : ∀ (r : Scalars) g x, M.K g (r • x) = r • M.K g x
  scalarD : ∀ (r : Scalars) a x, M.D a (r • x) = r • M.D a x
  regular : Function.Injective (fun x : X ↦ parameter • x)

namespace LocalEvaluation

variable [Module Scalars X] [IsScalarTower ℂ Scalars X]
  {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  (E : LocalEvaluation M Y) {A : Submodule Plane Y}

omit [IsScalarTower ℂ Scalars X] in
theorem filtration_parameter (y : Y) : E.e (t • y) = E.e y := by
  rw [E.coeff]
  simp [atFibre,t]

omit [IsScalarTower ℂ Scalars X] in
theorem inducing_parameter (y : Y) : E.e (Columns.s • y) = parameter • E.e y := by
  rw [E.coeff]
  simp [atFibre,Columns.s,parameter]

/-- The image extended to the local ring, inside the ambient module.
There is no assertion of injectivity on the fibre. -/
def image (A : Submodule Plane Y) : Submodule Scalars X :=
  Submodule.span Scalars (E.e '' (A : Set Y))

omit [IsScalarTower ℂ Scalars X] in
theorem mem_image {y : Y} (hy : y ∈ A) : E.e y ∈ E.image A :=
  Submodule.subset_span ⟨y,hy,rfl⟩

omit [IsScalarTower ℂ Scalars X] in
theorem image_stable (d : End ℂ X) (u : End Plane Y)
    (h : ∀ y ∈ A, u y ∈ A) (he : ∀ y, E.e (u y) = d (E.e y))
    (hd : ∀ (r : Scalars) x, d (r • x) = r • d x) :
    ∀ x ∈ E.image A, d x ∈ E.image A := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    rw [← he]
    exact E.mem_image (h y hy)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [hd]; exact Submodule.smul_mem _ r hx

theorem invariant (hk : Stable E.ρ A) (hd : Preserves E.D A) :
    M.Invariant ((E.image A).restrictScalars ℂ) :=
  ⟨fun g ↦ E.image_stable (M.K g) (E.ρ g) (hk g) (E.compact g) (fun r ↦ E.scalarK r g),
    fun a ↦ E.image_stable (M.D a) (E.D a) (hd a) (E.lie a) (fun r ↦ E.scalarD r a)⟩

def lattice (hk : Stable E.ρ A) (hd : Preserves E.D A) : ParameterLattice M where
  A := (E.image A).restrictScalars ℂ
  invariant := E.invariant hk hd
  z := parameter • (LinearMap.id : End ℂ X)
  regular := E.regular
  central := ⟨fun g x ↦ (E.scalarK parameter g x).symm,
    fun a x ↦ (E.scalarD parameter a x).symm⟩
  stable := fun _ hx ↦ (E.image A).smul_mem parameter hx

theorem closed (hk : Stable E.ρ A) (hd : Preserves E.D A) :
    ∀ (r : Scalars) x, x ∈ (E.lattice hk hd).A → r • x ∈ (E.lattice hk hd).A :=
  fun r _ hx ↦ (E.image A).smul_mem r hx

theorem parameter_action (hk : Stable E.ρ A) (hd : Preserves E.D A) :
    ∀ x, (E.lattice hk hd).z x = parameter • x := fun _ ↦ rfl

end LocalEvaluation
end BMSZ.Theory.LeviExtension
