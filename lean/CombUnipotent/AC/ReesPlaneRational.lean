import CombUnipotent.AC.ReesPlaneTypes
import CombUnipotent.AC.ReesRationalParts

/-! # Rationality on the polynomial model and its invariant subspaces
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct Classical
open BMSZ.Analysis.SectionTen.HarishChandra

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
variable {G A M E : Type} [Group G] [Ring A] [Algebra ℂ A] [AddCommGroup M]
    [Module A M] [AddCommGroup E] [Module ℂ E]
    (τ : Plane →ₐ[ℂ] A) (v : G →* Aˣ) (u : G →* End ℂ E)
    (j : underlying (algebraMap ℂ A) (ModuleCat.of A M) →ₗ[ℂ] Plane ⊗[ℂ] E)
    (hj : Function.Injective j)
    (hP : ∀ r : Plane, ∀ x : M, j (τ r • x : M) = r • j x)
    (he : ∀ g x, j (operators v (ModuleCat.of A M) g x) = (u g).lTensor Plane (j x))
variable {s : Cover G Q}

theorem rational_tensor (hu : Rational s u) :
    Rational s (fun g ↦ (u g).lTensor Plane) := by
  intro x
  induction x using TensorProduct.induction_on with
  | zero =>
    refine ⟨_,_,Expression.constant (0 : Plane ⊗[ℂ] E),
      Expression.constant (0 : Plane ⊗[ℂ] E),fun _ ↦ ?_⟩
    simp
  | tmul p x =>
    obtain ⟨A,B,ha,hb,h⟩ := hu x
    let f := TensorProduct.mk ℂ Plane E p
    refine ⟨_,_,ha.post f,hb.post f,fun g ↦ ?_⟩
    rw [LinearMap.lTensor_tmul]
    have e := congrArg f (h g)
    rw [map_smul,map_add,map_smul] at e
    exact e
  | add x y hx hy =>
    obtain ⟨A,B,ha,hb,h⟩ := hx
    obtain ⟨C,D,hc,hd,h'⟩ := hy
    refine ⟨_,_,ha.add hc,hb.add hd,fun g ↦ ?_⟩
    rw [map_add,smul_add,h g,h' g,smul_add]
    abel

include hj he in
theorem embedded_rational (hu : Rational s u) :
    Rational s (operators v (ModuleCat.of A M)) :=
  rational_sub (rational_tensor u hu) j hj he

end BMSZ.AC.Rees
