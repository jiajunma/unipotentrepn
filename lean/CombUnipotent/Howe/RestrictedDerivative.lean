import CombUnipotent.Howe.RestrictedOrbits

/-!
# The negative transpose on compact-finite vectors

The translates of a differentiated functional lie in the image of
the tensor product of the Lie algebra and its original compact span.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable (M : HC s X)

def transposeD : Q.g →ₗ[ℂ] End ℂ (Dual ℂ X) :=
  -(Dual.transpose.comp M.D)

theorem transpose_cov (g : G) (a : Q.g) (l : Dual ℂ X) :
    transposeAction M.K g (M.transposeD a l) =
      M.transposeD ⟨(s.rep g).conj a.val,Q.conj_mem_g (s.compact g).1 a.prop⟩
        (transposeAction M.K g l) := by
  let B : Q.g := ⟨(s.rep g).conj a.val,Q.conj_mem_g (s.compact g).1 a.prop⟩
  apply LinearMap.ext
  intro x
  have e : M.K g (M.K g⁻¹ x) = x := by
    change (M.K g * M.K g⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have h : M.K g (M.D a (M.K g⁻¹ x)) = M.D B x := by rw [M.cov,e]
  change -l (M.D a (M.K g⁻¹ x)) = -l (M.K g⁻¹ (M.D B x))
  rw [← h]
  change -l _ = -l ((M.K g⁻¹ * M.K g) _)
  rw [← map_mul,inv_mul_cancel,map_one]
  rfl

variable [FiniteDimensional ℂ V]

theorem restricted_d_stable (a : Q.g) (l : Dual ℂ X) (hl : l ∈ M.restricted) :
    M.transposeD a l ∈ M.restricted := by
  let T := HarishChandra.orbit (transposeAction M.K) l
  have : FiniteDimensional ℂ T := hl
  let F := TensorProduct.lift ((M.transposeD.flip.comp T.subtype).flip)
  apply M.in_restricted (S := LinearMap.range F)
  intro g
  rw [M.transpose_cov]
  let v : T := ⟨_,mem_orbit (transposeAction M.K) g l⟩
  let A : Q.g := ⟨(s.rep g).conj a.val,Q.conj_mem_g (s.compact g).1 a.prop⟩
  exact ⟨A ⊗ₜ[ℂ] v,by unfold F; rw [TensorProduct.lift.tmul]; rfl⟩

def restrictedD : Q.g →ₗ[ℂ] End ℂ M.restricted where
  toFun a := (M.transposeD a).restrict (M.restricted_d_stable a)
  map_add' a b := LinearMap.ext fun l ↦
    Subtype.ext (DFunLike.congr_fun (map_add M.transposeD a b) l.val)
  map_smul' c a := LinearMap.ext fun l ↦
    Subtype.ext (DFunLike.congr_fun (map_smul M.transposeD c a) l.val)

theorem restrictedD_apply (a : Q.g) (l : M.restricted) (x : X) :
    (M.restrictedD a l).val x = -l.val (M.D a x) := rfl

theorem restricted_bracket (a b : Q.g) :
    M.restrictedD (bracket a b) = M.restrictedD a * M.restrictedD b -
      M.restrictedD b * M.restrictedD a := by
  apply LinearMap.ext
  intro l
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change -l.val (M.D (bracket a b) x) = - -l.val (M.D b (M.D a x)) - - -l.val (M.D a (M.D b x))
  rw [M.lie,LinearMap.sub_apply,map_sub,neg_sub,neg_neg,neg_neg]
  rfl

end BMSZ.AC.HC
