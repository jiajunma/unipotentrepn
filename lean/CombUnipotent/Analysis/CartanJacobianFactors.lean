import CombUnipotent.Analysis.CartanJacobianCovariance

/-!
# Differentiating a KAK product in an ambient operator algebra

This version takes the ordinary derivatives of the three factors separately
and uses conjugation identities on the root vectors. The centralizer part
of the chosen angular section is arbitrary.
-/

noncomputable section
namespace BMSZ.Analysis.Polar

open Matrix Set RootDensity MeasureTheory

variable {G X : Type*} [Group G] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (R : Signature) (m : ℕ)

def direction (b : Module.Basis (Axes R m) ℝ (X × Coord R.rank))
    (A : Matrix (Angles R m) (Angles R m) ℝ) (v : X × Coord R.rank) : Axes R m → ℝ :=
  fromBlocks A 0 0 1 *ᵥ b.equivFun v

/-- First-order data of a matrix product. The group homomorphism can
forget the central kernel of a cover. -/
structure Factors (S : Set (X × Coord R.rank)) (F₀ : X × Coord R.rank → G) (B : Type*)
    [NormedRing B] [NormedAlgebra ℝ B] where
  ρ : G →* B
  U : X × Coord R.rank → B
  D : X × Coord R.rank → B
  V : X × Coord R.rank → B
  factor : (ρ ∘ F₀) = U * D * V
  differentiable : ∀ x ∈ S, DifferentiableAt ℝ U x ∧ DifferentiableAt ℝ D x ∧
    DifferentiableAt ℝ V x
  Φ : (Axes R m → ℝ) →ₗ[ℝ] B
  inj : Function.Injective Φ
  b : Module.Basis (Axes R m) ℝ (X × Coord R.rank)
  A : X → Matrix (Angles R m) (Angles R m) ℝ
  Q : (X × Coord R.rank) → Matrix (Axes R m) (Axes R m) ℝ
  unitDet : ∀ x ∈ S, |(Q x).det| = 1
  z : (X × Coord R.rank) → (X × Coord R.rank) → Fin m → ℝ
  left : ∀ x ∈ S, ∀ v, fderiv ℝ U x v =
    U x * Φ (leftColumn R m 0 (direction R m b (A x.1) v) (z x v))
  radial : ∀ x ∈ S, ∀ v, fderiv ℝ D x v =
    D x * Φ (radialColumn R m (direction R m b (A x.1) v))
  right : ∀ x ∈ S, ∀ v, fderiv ℝ V x v =
    Φ (rightColumn R m (direction R m b (A x.1) v) (z x v)) * V x
  shift : ∀ x ∈ S, ∀ u c, Φ (leftColumn R m 0 u c) * D x =
    D x * Φ (leftColumn R m x.2 u c)
  rotate : ∀ x ∈ S, ∀ w, Φ w * V x = V x * Φ (Q x *ᵥ w)

namespace Factors

variable {R m} {S : Set (X × Coord R.rank)} {F₀ : X × Coord R.rank → G} {B : Type*} [NormedRing B]
    [NormedAlgebra ℝ B] (F : Factors R m S F₀ B)

theorem smooth (x) (hx : x ∈ S) : DifferentiableAt ℝ (F.ρ ∘ F₀) x := by
  obtain ⟨hu,hd,hv⟩ := F.differentiable x hx
  rw [F.factor]
  exact (hu.mul hd).mul hv

theorem logarithmic (x) (hx : x ∈ S) (v) :
    fderiv ℝ (F.ρ ∘ F₀) x v =
      F.ρ (F₀ x) * F.Φ (frame R m x.2 (F.A x.1) (F.Q x) *ᵥ F.b.equivFun v) := by
  obtain ⟨hu,hd,hv⟩ := F.differentiable x hx
  rw [F.factor,fderiv_mul' (hu.mul hd) hv,fderiv_mul' hu hd,
    show F.ρ (F₀ x) = _ from congrFun F.factor x]
  change F.U x * F.D x * fderiv ℝ F.V x v +
    (F.U x * fderiv ℝ F.D x v + fderiv ℝ F.U x v * F.D x) * F.V x = _
  rw [F.left x hx,F.radial x hx,F.right x hx]
  rw [frame,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  let w := direction R m F.b (F.A x.1) v
  change _ = F.U x * F.D x * F.V x * F.Φ (F.Q x *ᵥ (block R m x.2 *ᵥ w))
  rw [← columns R m x.2 w (F.z x v), mul_assoc (F.U x * F.D x),← F.rotate x hx,
    map_add,map_add, mul_assoc (F.U x) (F.Φ _), F.shift x hx]
  noncomm_ring

theorem immersion (x) (hx : x ∈ S) (ha : (F.A x.1).det ≠ 0)
    (hr : x.2 ∉ walls R) : Function.Injective (fderiv ℝ (F.ρ ∘ F₀) x) := by
  let L := frame R m x.2 (F.A x.1) (F.Q x)
  have hu : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    apply abs_pos.mp
    unfold L
    rw [det_frame_of_abs R m _ _ (F.unitDet x hx)]
    exact mul_pos (abs_pos.mpr ha) (abs_pos.mpr (root_ne R hr))
  intro v w h
  rw [F.logarithmic x hx v,F.logarithmic x hx w] at h
  have h' := congrArg (F.ρ (F₀ x)⁻¹ * ·) h
  rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,
    ← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at h'
  exact F.b.equivFun.injective (Matrix.mulVec_injective_of_isUnit hu (F.inj h'))

def differential [MeasurableSpace G] [MeasureSpace X] {P : Chart G (X × Coord R.rank)} (F : Factors R m P.D P.F B)
    (hu : ∀ g x, x ∈ overlap P.F P.D g → UniqueDiffWithinAt ℝ (overlap P.F P.D g) x) :
    Differential R m P where
  b := F.b
  A := F.A
  Q := F.Q
  unitDet := F.unitDet
  compat g x hx := P.coframe F.ρ F.b F.Φ F.inj
    (fun y ↦ frame R m y.2 (F.A y.1) (F.Q y)) F.smooth F.logarithmic g x hx
    (hu g x hx)

end Factors
end BMSZ.Analysis.Polar
