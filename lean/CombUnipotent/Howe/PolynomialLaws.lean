import CombUnipotent.Howe.PolynomialOperators

/-!
# The prescribed Lie and compact operators on algebraic coinvariants

The full quotient uses every compact and Lie relation on the source.
The descent has already been constructed in AC.Full. Test equations
on the classes of pure tensors to verify the remaining laws.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}

namespace Model
variable (Z : Model s t α β b) (M : HC s X)

theorem on_classes {U : Type*} [AddCommGroup U] [Module ℂ U]
    {F T : Z.Full M →ₗ[ℂ] U} (h : ∀ p x, F (Z.q M p x) = T (Z.q M p x)) : F = T := by
  apply LinearMap.ext
  intro w
  have hw : w ∈ Submodule.span ℂ {y | ∃ p x, Z.q M p x = y} := by rw [Z.spans]; exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem _ hm => obtain ⟨p,x,rfl⟩ := hm; exact h p x
  | zero => rw [map_zero,map_zero]
  | add _ _ _ _ hr ht => rw [map_add,map_add,hr,ht]
  | smul _ _ _ he => rw [map_smul,map_smul,he]

theorem K_class (k : H) (p : Pol ι) (x : X) :
    Z.K M k (Z.q M p x) = Z.q M (b.move k p) x := rfl

theorem D_class (A : P.g) (p : Pol ι) (x : X) :
    Z.D M A (Z.q M p x) = Z.q M (Z.omegaLeft A p) x := rfl

def fullCompact : H →* Module.End ℂ (Z.Full M) where
  toFun := Z.K M
  map_one' := Z.on_classes M fun p x ↦ by rw [K_class,Z.move_one]; rfl
  map_mul' g h := Z.on_classes M fun p x ↦ by
    rw [K_class,Z.move_mul]
    rfl

def fullLie : P.g →ₗ[ℂ] Module.End ℂ (Z.Full M) where
  toFun := Z.D M
  map_add' A B := Z.on_classes M fun p x ↦ by
    simp only [LinearMap.add_apply,D_class,← targetLie_apply,map_add]
  map_smul' c A := Z.on_classes M fun p x ↦ by
    simp only [RingHom.id_apply,LinearMap.smul_apply,D_class,← targetLie_apply,map_smul]

theorem full_bracket (A B : P.g) :
    Z.D M (bracket A B) = Z.D M A * Z.D M B - Z.D M B * Z.D M A := by
  apply Z.on_classes M
  intro p x
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,D_class,omega_bracket,map_sub]

theorem full_covariant (k : H) (A : P.g) (w : Z.Full M) :
    Z.K M k (Z.D M A w) =
      Z.D M ⟨(t.rep k).conj A.val,P.conj_mem_g (t.compact k).1 A.prop⟩ (Z.K M k w) := by
  let A' : P.g := ⟨(t.rep k).conj A.val,P.conj_mem_g (t.compact k).1 A.prop⟩
  have he : Z.K M k * Z.D M A = Z.D M A' * Z.K M k := by
    apply Z.on_classes M
    intro p x
    simp only [mul_apply_eq_comp,D_class,K_class,omega_covariant,A']
  exact DFunLike.congr_fun he w

theorem full_laws :
    (∀ k, Z.fullCompact M k = Z.K M k) ∧ (∀ A, Z.fullLie M A = Z.D M A) ∧
    (∀ A B, Z.fullLie M (bracket A B) =
      Z.fullLie M A * Z.fullLie M B - Z.fullLie M B * Z.fullLie M A) ∧
    (∀ k A w, Z.fullCompact M k (Z.fullLie M A w) =
      Z.fullLie M ⟨(t.rep k).conj A.val,P.conj_mem_g (t.compact k).1 A.prop⟩
        (Z.fullCompact M k w)) :=
  ⟨fun _ ↦ rfl,fun _ ↦ rfl,Z.full_bracket M,Z.full_covariant M⟩

end Model
end BMSZ.AC
