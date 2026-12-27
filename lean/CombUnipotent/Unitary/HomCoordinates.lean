import CombUnipotent.Unitary.Conjugation

/-! # Adjoints and the two Gómez–Zhu moment coordinates for the ordinary tensor -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace HomModel
open scoped TensorProduct
open Moment
variable (Q R) (b : RealBasis R)

/-- A tensor as an ordinary linear map from the small to the large
standard module. The small group's action will be conjugated by j. -/
def arrow (z : V ⊗[ℂ] W) : W →ₗ[ℂ] V := (left R z).comp b.j

/-- The adjoint uses the source form R and the target form -i Q,
which gives the symplectic form in Construction §12.2. -/
def adj (z : V ⊗[ℂ] W) : V →ₗ[ℂ] W := Complex.I • b.j.comp (right Q z)

def twist (L : Module.End ℂ W) : Module.End ℂ W :=
  b.j.comp (L.comp b.j)

theorem adjoint (z : V ⊗[ℂ] W) (y : W) (x : V) :
    -Complex.I * Q.B (arrow R b z y) x = R.B y (adj Q R b z x) := by
  change -Complex.I * Q.B (left R z (b.j y)) x =
    R.B y (Complex.I • b.j (right Q z x))
  have he : R.B y (b.j (right Q z x)) = R.B (right Q z x) (b.j y) := by
    rw [← b.twice y, b.anti, R.herm, b.twice]
  rw [transpose,R.smul_right,he,Complex.conj_I]

theorem composite (z t : V ⊗[ℂ] W) :
    (arrow R b t).comp (adj Q R b z) =
      Complex.I • (left R t).comp (right Q z) := by
  ext x
  change left R t (b.j (Complex.I • b.j (right Q z x))) =
    Complex.I • left R t (right Q z x)
  simp [map_smulₛₗ,b.twice]

theorem target (z : V ⊗[ℂ] W) :
    (arrow R b z).comp (adj Q R b z) = Complex.I • top Q R z :=
  composite Q R b z z

theorem source (z : V ⊗[ℂ] W) :
    (adj Q R b z).comp (arrow R b z) =
      twist R b (-Complex.I • bottom Q R z) := by
  ext y
  change Complex.I • b.j (right Q z (left R z (b.j y))) =
    b.j (-Complex.I • right Q z (left R z (b.j y)))
  simp [map_smulₛₗ]

theorem untwist (L : Module.End ℂ W) : twist R b (twist R b L) = L := by
  ext y
  simp [twist,b.twice]

end HomModel

end BMSZ.TypeA.Induction
