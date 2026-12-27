import CombUnipotent.Analysis.SymplecticSumExtension
import CombUnipotent.Analysis.SymplecticSumSquare

/-! # Compact squares for the three kinds with unitary maximal compact subgroup -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module ClassicalSpace
open scoped InnerProductSpace

variable {X Y Z W : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace X} {Q : ClassicalSpace Y} {R : ClassicalSpace Z} {D : ClassicalSpace W}


namespace OrthogonalSum
open LinearMap

variable (P) (v : Module.End ℂ (Module.End.eigenspace P.S 1)) (hd : P.d = -1)
  (hv : ∀ x y, P.h (v x) (v y) = P.h x y)

include hv in
theorem grade_pair (x y : Module.End.eigenspace P.S 1) :
    P.B (v x) (P.J (v y)) = P.B x (P.J y) := by
  have h := hv x y
  unfold ClassicalSpace.h at h
  rw [P.L_eq_phase_S,P.L_eq_phase_S x,grade_eigen,grade_eigen,LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_left] at h
  exact mul_left_cancel₀ P.phase_ne_zero h

include hd hv in
theorem extend_B (x y : X) :
    P.B (extend P v x) (extend P v y) = P.B x y := by
  obtain ⟨a,b,rfl⟩ := grade_decomposition P hd x
  obtain ⟨c,d,rfl⟩ := grade_decomposition P hd y
  have hp (x y : Module.End.eigenspace P.S 1) :
      P.B x y = 0 := isotropic_plus P hd _ _ (grade_eigen P x) (grade_eigen P y)
  have hn (x y : Module.End.eigenspace P.S 1) : P.B (P.J x) (P.J y) = 0 :=
    isotropic_minus P hd _ _ (conjugate_eigen P hd x) (conjugate_eigen P hd y)
  rw [map_add (extend P v),map_add (extend P v),extend_pos P v hd,extend_pos P v hd,extend_neg P v hd,extend_neg P v hd]
  simp only [LinearMap.BilinForm.add_left,LinearMap.BilinForm.add_right,hp,hn,
    P.B_swap (v c) (P.J (v b)),P.B_swap c (P.J b),grade_pair P v hv]

include hd in
theorem extend_square (g : P.realGroup) (hsq : ∀ x, (v (v x)).val = g.val x) (x : X) :
    extend P v (extend P v x) = g.val x := by
  obtain ⟨a,b,rfl⟩ := grade_decomposition P hd x
  rw [map_add,extend_pos P v hd,extend_neg P v hd,map_add,extend_pos P v hd,extend_neg P v hd,
    hsq,hsq,map_add]
  exact congrArg (g.val a.val + ·) (g.property.2 b)

include hd in
theorem compact_square [FiniteDimensional ℂ X] (g : P.realGroup) (hg : g.val ∈ P.compactGroup) :
    ∃ a : P.realGroup, a.val ∈ P.compactGroup ∧ a * a = g := by
  obtain ⟨v,hv,hsq⟩ := grade_square P g hg
  have hi : Function.Injective (extend P v) := by
    intro x y he
    apply g.val.injective
    rw [← extend_square P v hd g hsq x,← extend_square P v hd g hsq y,he]
  let u := LinearEquiv.ofInjectiveEndo (extend P v) hi
  have hu : u ∈ P.realGroup := ⟨extend_B P v hd hv,extend_J P v hd⟩
  have hk : u ∈ P.complexK := P.mem_complexK.mpr ⟨hu.1,extend_S P v hd⟩
  exact ⟨⟨u,hu⟩,⟨hu,hk.2⟩,Subtype.ext (LinearEquiv.ext (extend_square P v hd g hsq))⟩


end OrthogonalSum
end BMSZ.Analysis.Symplectic
