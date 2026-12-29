import CombUnipotent.LeviExtension.EffectiveProduct

/-! # Testing a matrix family by its scalar coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S X Y : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {T : Subalgebra ℂ (G → S)}

/-- All linear coordinates of this matrix family are in the
specified algebra of scalar functions. -/
def inside (T : Subalgebra ℂ (G → S)) (u : G → S ⊗[ℂ] X) : Prop :=
  ∀ l : Dual ℂ X, (fun g ↦ read l (u g)) ∈ T

namespace inside

variable {u v : G → S ⊗[ℂ] X}

theorem add (hu : inside T u) (hv : inside T v) :
    inside T (fun g ↦ u g + v g) := by
  intro l
  simp only [map_add]
  exact T.add_mem (hu l) (hv l)

theorem sub (hu : inside T u) (hv : inside T v) :
    inside T (fun g ↦ u g - v g) := by
  intro l
  simp only [map_sub]
  exact T.sub_mem (hu l) (hv l)

theorem scalar (hu : inside T u) {c : G → S} (hc : c ∈ T) :
    inside T (fun g ↦ c g • u g) := by
  intro l
  simp only [read_smul]
  exact T.mul_mem hc (hu l)

theorem basic (T : Subalgebra ℂ (G → S)) (x : X) :
    inside T (fun _ ↦ (1 : S) ⊗ₜ[ℂ] x) := by
  intro l
  simp only [read_pure,← Algebra.algebraMap_eq_smul_one]
  exact T.algebraMap_mem _

theorem post (hu : inside T u) (f : X →ₗ[ℂ] Y) :
    inside T (fun g ↦ f.lTensor S (u g)) := by
  intro l
  simp only [read_map]
  exact hu _

theorem mono (hu : inside T u) {B : Subalgebra ℂ (G → S)} (h : T ≤ B) :
    inside B u := fun l ↦ h (hu l)

variable {A : Type} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
  {x y : G → S ⊗[ℂ] A}

theorem mul (hx : inside T x) (hy : inside T y) :
    inside T (fun g ↦ x g * y g) := by
  intro l
  let b := Module.finBasis ℂ A
  simp only [read_product b,← Finset.sum_fn]
  exact Subalgebra.sum_mem _ fun i _ ↦ T.mul_mem (hx _) (hy _)

theorem pow (hx : inside T x) (n : ℕ) : inside T (fun g ↦ x g ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact basic T (1 : A)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hx

end inside

end BMSZ.Theory.LeviExtension.Effective
