import CombUnipotent.Howe.LieRealExtension

/-!
# Extending the real commutator identity

Check the identity separately in each variable by the original real
form, using the same matrix product for the two commutators.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.Polar.Lie Analysis.RootDensity
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V X : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V}

theorem bracket_mix_left (a b z : Q.g) :
    bracket (a + Complex.I • b) z = bracket a z + Complex.I • bracket b z := by
  apply Subtype.ext
  change (a.val + Complex.I • b.val) * z.val - z.val * (a.val + Complex.I • b.val) =
    a.val * z.val - z.val * a.val + Complex.I • (b.val * z.val - z.val * b.val)
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
  abel

theorem bracket_mix_right (a b z : Q.g) :
    bracket z (a + Complex.I • b) = bracket z a + Complex.I • bracket z b := by
  apply Subtype.ext
  change z.val * (a.val + Complex.I • b.val) - (a.val + Complex.I • b.val) * z.val =
    z.val * a.val - a.val * z.val + Complex.I • (z.val * b.val - b.val * z.val)
  rw [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub]
  abel

theorem complex_bracket (D : Q.g →ₗ[ℂ] Module.End ℂ X)
    (h : ∀ x y : real Q, D (realInclusion Q (realBracket x y)) =
      D (realInclusion Q x) * D (realInclusion Q y) -
        D (realInclusion Q y) * D (realInclusion Q x)) (a b : Q.g) :
    D (bracket a b) = D a * D b - D b * D a := by
  have f (x y : real Q) : D (bracket (realInclusion Q x) (realInclusion Q y)) =
      D (realInclusion Q x) * D (realInclusion Q y) -
        D (realInclusion Q y) * D (realInclusion Q x) := h x y
  have g (x : real Q) : D (bracket (realInclusion Q x) b) =
      D (realInclusion Q x) * D b - D b * D (realInclusion Q x) := by
    obtain ⟨y,z,rfl⟩ := real_split b
    rw [bracket_mix_right,map_add,map_smul,f,f,map_add,map_smul,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,smul_sub]
    abel
  obtain ⟨x,y,rfl⟩ := real_split a
  rw [bracket_mix_left,map_add,map_smul,g,g,map_add,map_smul,add_mul,mul_add,
    smul_mul_assoc,mul_smul_comm,smul_sub]
  abel

end BMSZ.AC
