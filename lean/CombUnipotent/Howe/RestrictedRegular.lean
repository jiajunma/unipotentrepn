import CombUnipotent.Howe.RestrictedDerivative
import CombUnipotent.AC.Deck

/-!
# Regularity of the compact-finite dual on both sheets

Each compact orbit span of a functional is finite-dimensional. Its
coordinates are evaluations on vectors of the original module.
Matrix inversion is polynomial for the isometry group, and the
extra vacuum square restores the original sheet convention.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open Analysis.SectionTen Analysis.SectionTen.HarishChandra ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V G X Y U : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup U] [Module ℂ U]
  {Q : ClassicalSpace V} {s : Cover G Q}
open OrbitFibre

namespace HC
variable (M : HC s X)

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 500000 in
theorem finite_test (l m : M.restricted) (D : Dual ℂ M.restricted) :
    ∃ x : X, (∀ g, D (M.restrictedK g l) = l.val (M.K g⁻¹ x)) ∧ D m = m.val x := by
  let S := HarishChandra.orbit M.restrictedK l ⊔ Submodule.span ℂ {m}
  have := M.restrictedK_finite l
  have : FiniteDimensional ℂ S := by unfold S; infer_instance
  let i : S →ₗ[ℂ] Dual ℂ X := M.restricted.subtype.comp S.subtype
  have ho : Function.Surjective i.flip := finite_evaluations (X := X) (U := S) i
    (M.restricted.subtype_injective.comp S.subtype_injective)
  let d : Dual ℂ S := D.comp S.subtype
  obtain ⟨x,hx⟩ := ho d
  have he (f : M.restricted) (h : f ∈ S) : D f = f.val x :=
    (DFunLike.congr_fun hx (⟨f,h⟩ : S)).symm
  exact ⟨x,fun g ↦ he _ (Submodule.mem_sup_left (mem_orbit _ _ _)),
    he m (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton m)))⟩

variable [FiniteDimensional ℂ V]

theorem restricted_coefficient (hs : ClassicalCover s) (l : M.restricted)
    (D : Dual ℂ M.restricted) : ∃ a b : G → ℂ, MatrixMap s a ∧ MatrixMap s b ∧
      ∀ g, s.vacuum g * D (M.restrictedK g l) = a g + s.vacuum g * b g := by
  obtain ⟨x,hx,_⟩ := M.finite_test l 0 D
  obtain ⟨A,B,hA,hB,he⟩ := M.reg x
  obtain ⟨p,hp⟩ := hs.square
  have hs' : MatrixMap s (fun g ↦ s.vacuum g ^ 2) := Joint.polynomial_matrix p hp
  have ha : MatrixMap s (fun g ↦ A (Infinitesimal.point (s.rep g).toLinearMap)) :=
    ⟨A,hA,fun _ ↦ rfl⟩
  have hb : MatrixMap s (fun g ↦ B (Infinitesimal.point (s.rep g).toLinearMap)) :=
    ⟨B,hB,fun _ ↦ rfl⟩
  refine ⟨_,_,hs'.smul (ha.inv.post l.val),hb.inv.post l.val,fun g ↦ ?_⟩
  have hg : s.vacuum g ^ 2 * s.vacuum g⁻¹ = s.vacuum g := by
    rw [sq,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
  have h := congrArg l.val (he g⁻¹)
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at h
  rw [hx]
  conv => lhs; rw [← hg,mul_assoc,h,mul_add,← mul_assoc (s.vacuum g ^ 2) (s.vacuum g⁻¹),hg]
  rfl

theorem restricted_regular (hs : ClassicalCover s) : Rational s M.restrictedK := by
  suffices ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (K : G →* End ℂ Y),
      (∀ l, FiniteDimensional ℂ (HarishChandra.orbit K l)) →
      (∀ l (D : Dual ℂ Y), ∃ a b : G → ℂ, MatrixMap s a ∧ MatrixMap s b ∧
        ∀ g, s.vacuum g * D (K g l) = a g + s.vacuum g * b g) → Rational s K by
    exact this M.restricted M.restrictedK M.restrictedK_finite (M.restricted_coefficient hs)
  intro Y _ _ K hf hc l
  let T := HarishChandra.orbit K l
  have : FiniteDimensional ℂ T := hf l
  let B := finBasis ℂ T
  choose D hD using fun i ↦ (B.coord i).exists_extend (p := T)
  choose a b ha hb he using fun i ↦ hc l (D i)
  obtain ⟨A,hA,eA⟩ := MatrixMap.sum Finset.univ
    (fun i ↦ (ha i).smul (MatrixMap.constant (B i).val))
  obtain ⟨C,hC,eC⟩ := MatrixMap.sum Finset.univ
    (fun i ↦ (hb i).smul (MatrixMap.constant (B i).val))
  refine ⟨A,C,hA,hC,fun g ↦ ?_⟩
  let t : T := ⟨_,mem_orbit K g l⟩
  have h (i) : D i (K g l) = B.repr t i := DFunLike.congr_fun (hD i) t
  have eq : (∑ i, D i (K g l) • (B i).val) = K g l := by
    simp_rw [h]
    exact (show (∑ i, B.repr t i • T.subtype (B i)) = T.subtype t by
      simp only [← T.subtype.map_smul]
      rw [← map_sum,B.sum_repr])
  rw [eA,eC,← eq,Finset.smul_sum,Finset.smul_sum]
  simp_rw [smul_smul,he,add_smul,Finset.sum_add_distrib]

end HC
end BMSZ.AC
