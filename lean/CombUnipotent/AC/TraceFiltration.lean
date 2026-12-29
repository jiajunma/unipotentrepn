import CombUnipotent.AC.TraceGenerators
import CombUnipotent.Analysis.IntegralFockLevel

/-! # The joint quotient on the union of a smooth filtration -/

noncomputable section

namespace BMSZ.AC
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open PolynomialActions
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

namespace Model

/-- On the union of the smooth levels the trace maps and the entire
filtration restrict canonically. -/
def restrictedLayers (F : Layers V X) : Layers V (alg F) where
  space n := (F.space n).comap (alg F).subtype
  start := by
    rw [F.start,Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr (alg F).subtype_injective
  mono _ _ h := Submodule.comap_mono (F.mono h)
  act := noncompact F
  step a n x hx := F.step a n x.val hx
  bracket a b n x hx := F.bracket a b n x.val hx

variable {F : Layers V X} {J K : Type}
  (M : HC s (alg F)) (D : Fock.Joint F ι J K)

/-- In this comparison all classes are classes of the same tensor. -/
def jointEquiv (he : Z.relations M = D.relations) : Z.Full M ≃ₗ[ℂ] D.Lift :=
  Submodule.quotEquivOfEq _ _ he

theorem joint_pure (he : Z.relations M = D.relations) (p : Pol ι) (x : alg F) :
    Z.jointEquiv M D he (Z.q M p x) = D.value p x.val := by
  rw [D.value_alg]
  rfl

theorem joint_weight (he : Z.relations M = D.relations) (n : ℕ) :
    (level (restrictedLayers F) (Z.q M) n).map (Z.jointEquiv M D he).toLinearMap =
      level F D.value n := by
  unfold level
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext y
  constructor
  · rintro ⟨_,⟨d,m,p,x,h,rfl⟩,rfl⟩
    exact ⟨d,m,p,⟨x.val.val,x.prop⟩,h,(Z.joint_pure M D he p.val x.val).symm⟩
  rintro ⟨d,m,p,x,h,rfl⟩
  let v : (restrictedLayers F).space m := ⟨algebraic x,x.prop⟩
  exact ⟨_,⟨d,m,p,v,h,rfl⟩,Z.joint_pure M D he p.val v.val⟩

theorem joint_operator (he : Z.relations M = D.relations) (T : Module.End ℂ (Pol ι))
    (hl : ∀ A p, T (Z.omega A p) = Z.omega A (T p))
    (hk : ∀ g p, T (a g p) = a g (T p)) (hD : D.Central T) (x : Z.Full M) :
    Z.jointEquiv M D he (Z.induced M T hl hk x) = hD.induced (Z.jointEquiv M D he x) := by
  obtain ⟨u,rfl⟩ := (Z.relations M).mkQ_surjective x
  rfl

/-- The unfiltered equality, the chosen quotient map and all its levels.
The last clause applies to target operators on the polynomial factor. -/
def JointComparison : Prop :=
  Z.relations M = D.relations ∧
  ∃ E : Z.Full M ≃ₗ[ℂ] D.Lift,
    (∀ p (x : alg F), E (Z.q M p x) = D.value p x.val) ∧
    (∀ n, (level (restrictedLayers F) (Z.q M) n).map E.toLinearMap = level F D.value n) ∧
    ∀ (T : Module.End ℂ (Pol ι)) (hl : ∀ A p, T (Z.omega A p) = Z.omega A (T p))
      (hk : ∀ g p, T (a g p) = a g (T p)) (hD : D.Central T) (x : Z.Full M),
      E (Z.induced M T hl hk x) = hD.induced (E x)

theorem joint_comparison (he : Z.relations M = D.relations) : Z.JointComparison M D :=
  ⟨he,Z.jointEquiv M D he,Z.joint_pure M D he,Z.joint_weight M D he,Z.joint_operator M D he⟩

end Model

end BMSZ.AC
