import CombUnipotent.AC.PacketObjects
import CombUnipotent.AC.PacketTails
import CombUnipotent.AC.PacketFromGD
import CombUnipotent.AC.PacketMemberBits
import CombUnipotent.AC.PacketOrthogonalBound

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
open Orbit Counting Quaternionic SignatureCounts

variable {xs : DualPart} {k : Analysis.Kind} {z : Orbit.Signs}
variable {T : Type} [Finite T]

/-- Separate the real determinant coordinates on one transverse fibre. -/
theorem transverse_fibre_bound
    {n : ℕ} (X : Fin n → Pair s)
    (h : ∀ i k, Same (X i) (X k) → i = k)
    (p q m : ℤ) (j : T → ℕ) (r : T → Bool) (u v : T → ℤ)
    (ht : ∀ t, (p - 2 * m + v t) + (q - 2 * m + u t) = 2 * ((j t : ℤ) + 1))
    (f : Fin n → T) (x y : Fin n → Bool) (s₁ s₂ d₁ d₂ : Fin n → ℤ)
    (hg : ∀ i k, f i = f k → x i = x k → y i = y k → Same (X i) (X k))
    (hx : ∀ i, 0 ≤ p - 2 * m + s₁ i ∧ s₁ i ≤ v (f i) ∧
      (s₁ i = v (f i) → p - 2 * m + s₁ i = 0 → d₁ i = s₁ i) ∧
      (p - 2 * m + d₁ i = 0 → x i = false))
    (hy : ∀ i, 0 ≤ q - 2 * m + s₂ i ∧ s₂ i ≤ u (f i) - (if r (f i) then 1 else 0) ∧
      (s₂ i = u (f i) - (if r (f i) then 1 else 0) → q - 2 * m + s₂ i = 0 → d₂ i = s₂ i) ∧
      (q - 2 * m + d₂ i = 0 → y i = false))
    (t : T) :
    Nat.card {i : Fin n // f i = t} ≤
      capacity (j t) (r t) (p - 2 * m + v t) (q - 2 * m + u t) := by
  classical
  have hsep : ∀ i k, f i = f k → x i = x k → y i = y k → i = k :=
    index_separation_of_gd X f x y h hg
  refine orthogonal_fibre_bound (A := {i : Fin n // f i = t})
    (j t) (r t) p q m (u t) (v t) (ht t)
    (fun i => x i.val) (fun i => y i.val)
    (fun i => s₁ i.val) (fun i => s₂ i.val)
    (fun i => d₁ i.val) (fun i => d₂ i.val) ?_ ?_ ?_
  · intro i
    simpa only [i.property] using hx i.val
  · intro i
    simpa only [i.property] using hy i.val
  · exact bits_separate_fibre f x y hsep t

end BMSZ.AC.PacketDescent
