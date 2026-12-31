import CombUnipotent.LeviExtension.PencilFourGrading
import CombUnipotent.LeviExtension.PencilDyadSkew
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # The pencil four-slope belongs to the parabolic part -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The pencil four-slope belongs to the parabolic part. -/
theorem pencil_four_sign (T : End ℂ V) (u v : V) (he : Q.ε = -1) (hd : Q.d = -1) (ht : T ∈ Q.p) (hs : Q.S u = v) : pencilFourSlope Q T u v ∈ Q.p := by
  have hA_skew : pencilDyad Q u (T v) ∈ Q.g :=
    pencil_dyad_skew u (T v) he
  have hC_skew : pencilDyad Q v (T u) ∈ Q.g :=
    pencil_dyad_skew v (T u) he
  have hSv : Q.S v = u := by
    rw [← hs, Q.S_sq]
  have hAeq : ∀ x : V, Q.S (pencilDyad Q u (T v) x) =
      pencilDyad Q v (T u) (Q.S x) :=
    pencil_four_grading (T := T) (u := u) (v := v)
      (hd := hd) (ht := ht) (hs := hs)
  have hCeq : ∀ x : V, Q.S (pencilDyad Q v (T u) x) =
      pencilDyad Q u (T v) (Q.S x) :=
    pencil_four_grading (T := T) (u := v) (v := u)
      (hd := hd) (ht := ht) (hs := hSv)
  change pencilFourSlope Q T u v ∈ Q.g ∧
    ∀ x : V, Q.S (pencilFourSlope Q T u v x) =
      -(pencilFourSlope Q T u v (Q.S x))
  constructor
  · change ∀ x y : V, Q.B (pencilFourSlope Q T u v x) y +
      Q.B x (pencilFourSlope Q T u v y) = 0
    intro x y
    have h1 := hA_skew x y
    have h2 := hC_skew x y
    simp only [pencilFourSlope, LinearMap.smul_apply, LinearMap.sub_apply,
      map_sub, map_smul, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * h1 - (1 / 2 : ℂ) * h2
  · intro x
    simp only [pencilFourSlope, LinearMap.smul_apply, LinearMap.sub_apply,
      map_smul, map_sub]
    rw [hAeq x, hCeq x]
    simp only [smul_sub]
    abel

end BMSZ.Theory.LeviExtension.Effective
