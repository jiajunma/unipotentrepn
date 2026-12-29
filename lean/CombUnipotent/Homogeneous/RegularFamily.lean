import CombUnipotent.Homogeneous.RegularOperations
import CombUnipotent.Homogeneous.PolynomialVector

/-! # Regular germs of families of linear maps -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap
open scoped Classical

variable {K X Y : Type*} [Field K] {A : CoordAlg K X} {B : CoordAlg K Y} {x : X}
  {V W Z : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Regularity of all scalar matrix coefficients at a point. -/
def RegFamily (A : CoordAlg K X) (T : X → V →ₗ[K] W) (x : X) : Prop :=
  ∀ (v : V) (l : Module.Dual K W), RegAt A (fun t ↦ l (T t v)) x

namespace RegFamily
variable {T S : X → V →ₗ[K] W}

theorem const (A : CoordAlg K X) (L : V →ₗ[K] W) (x : X) :
    RegFamily A (fun _ ↦ L) x := fun _ _ ↦ RegAt.constant _ _ _

theorem of_poly (h : ∀ v, PolynomialVector A (fun t ↦ T t v)) (x : X) :
    RegFamily A T x := fun v l ↦ RegAt.polynomial (h v l) x

theorem congr (h : RegFamily A T x) (p : A) (hp : p.val x ≠ 0)
    (he : ∀ t, p.val t ≠ 0 → ∀ v, T t v = S t v) : RegFamily A S x :=
  fun v l ↦ (h v l).congr p hp (fun t ht ↦ congrArg l (he t ht v))

theorem mono {D : CoordAlg K X} (h : RegFamily A T x) (hd : A ≤ D) : RegFamily D T x :=
  fun v l ↦ (h v l).mono hd

theorem pull {u : Y → X} {y : Y} (h : RegFamily A T (u y)) (hu : RegularPull B A u) :
    RegFamily B (fun t ↦ T (u t)) y :=
  fun v l ↦ (h v l).pull hu

theorem comp [FiniteDimensional K W] {L : X → W →ₗ[K] Z} (hL : RegFamily A L x)
    (hT : RegFamily A T x) : RegFamily A (fun t ↦ L t ∘ₗ T t) x := by
  let e := Module.finBasis K W
  intro v l
  have he : (fun t ↦ l ((L t ∘ₗ T t) v)) =
      (fun t ↦ ∑ j, e.coord j (T t v) * l (L t (e j))) := by
    funext t
    have hh := congrArg (l.comp (L t)) (e.sum_repr (T t v))
    simp only [map_sum,map_smul,smul_eq_mul] at hh
    exact hh.symm
  rw [he]
  exact RegAt.sum Finset.univ (fun j t ↦ e.coord j (T t v) * l (L t (e j)))
    (fun j _ ↦ (hT v (e.coord j)).mul (hL (e j) l))

end RegFamily

end BMSZ.Homogeneous
