import CombUnipotent.Theory.FineExteriorHom
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Compact Frobenius reciprocity for scalar inducing characters -/

noncomputable section

namespace BMSZ.Theory.FineExterior
open scoped Classical

variable {G K H : Type} [Group G] [Group K] [Group H]

/-- The compact Levi equivariance condition on a functional. -/
def Weight (r : H →* K) (η : H → ℂ) (T : Action K) :
    Submodule ℂ (Module.Dual ℂ T.V) where
  carrier := {f | ∀ h v, f (T.act (r h) v) = η h * f v}
  zero_mem' := by intro h v; simp
  add_mem' := by
    intro f g hf hg h v
    change f (T.act (r h) v) + g (T.act (r h) v) = η h * (f v + g v)
    rw [hf,hg,mul_add]
  smul_mem' := by
    intro c f hf h v
    change c * f (T.act (r h) v) = η h * (c * f v)
    rw [hf,mul_left_comm]

/-- Continuous right translates spanning a finite-dimensional subspace
suffice for the compact picture of smooth induction. -/
def RightFinite (f : K → ℂ) : Prop :=
  ∃ S : Submodule ℂ (K → ℂ), Module.Finite ℂ S ∧ ∀ k, (fun x ↦ f (x*k)) ∈ S

variable [TopologicalSpace K]

/-- Restriction to the compact group in the convention of right translation.
The extension condition only concerns continuous, right finite functions
satisfying the compact Levi transformation law. -/
structure Picture (i : K →* G) (r : H →* K) (η : H → ℂ) (X : Action G) where
  eval : K → X.V →ₗ[ℂ] ℂ
  separates : ∀ {v w}, (∀ k, eval k v = eval k w) → v = w
  translate : ∀ k x v, eval x (X.act (i k) v) = eval (x*k) v
  covariant : ∀ h x v, eval (r h*x) v = η h * eval x v
  extend : ∀ f : K → ℂ, Continuous f → RightFinite f →
    (∀ h x, f (r h*x) = η h * f x) → ∃ v, ∀ x, eval x v = f x

variable {i : K →* G} {r : H →* K} {η : H → ℂ} {X : Action G}
    (P : Picture i r η X) (T : Action K)

namespace Picture
/-- Evaluation at the identity takes a compact intertwiner to a compact
Levi weight functional. -/
def atOne : Hom i T X →ₗ[ℂ] Weight r η T where
  toFun f := ⟨(P.eval 1).comp f.val.toLinearMap, by
    intro h v
    change P.eval 1 (f.val (T.act (r h) v)) = η h * P.eval 1 (f.val v)
    rw [mem.mp f.property,P.translate,one_mul,← P.covariant,mul_one]⟩
  map_add' f g := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact map_add (P.eval 1) (f.val v) (g.val v)
  map_smul' c f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact map_smul (P.eval 1) c (f.val v)

theorem atOne_injective : Function.Injective (P.atOne T) := by
  intro f g h
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  apply P.separates
  intro k
  have he := congrArg (fun u : Weight r η T ↦ u.val (T.act k v)) h
  change P.eval 1 (f.val (T.act k v)) = P.eval 1 (g.val (T.act k v)) at he
  rwa [mem.mp f.property,mem.mp g.property,P.translate,P.translate,one_mul] at he

variable [FiniteDimensional ℂ T.V]

include P in
theorem finite : FiniteDimensional ℂ (Hom i T X) :=
  FiniteDimensional.of_injective (P.atOne T) (P.atOne_injective T)

theorem atOne_surjective (hc : ∀ v, Continuous fun k ↦ T.act k v) :
    Function.Surjective (P.atOne T) := by
  intro f
  let c : T.V →ₗ[ℂ] (K → ℂ) := LinearMap.pi fun k ↦ f.val.comp (T.act k)
  have hex (v : T.V) : ∃ y, ∀ x, P.eval x y = f.val (T.act x v) := by
    refine P.extend (c v) (f.val.continuous_of_finiteDimensional.comp (hc v))
      ⟨LinearMap.range c, inferInstance, fun k ↦ ⟨T.act k v, ?_⟩⟩ ?_
    · ext x
      change f.val (T.act x (T.act k v)) = f.val (T.act (x*k) v)
      rw [map_mul]; rfl
    · intro h x
      change f.val (T.act (r h*x) v) = η h * f.val (T.act x v)
      rw [map_mul]
      exact f.property h (T.act x v)
  choose y hy using hex
  let u : T.V →ₗ[ℂ] X.V :=
    { toFun := y
      map_add' := by
        intro v w
        apply P.separates
        intro k
        rw [map_add,hy,hy,hy,map_add,map_add]
      map_smul' := by
        intro b v
        apply P.separates
        intro k
        rw [RingHom.id_apply,map_smul,hy,hy,map_smul,map_smul] }
  have hu : LinearMap.toContinuousLinearMap u ∈ Hom i T X := by
    intro k v
    apply P.separates
    intro x
    change P.eval x (y (T.act k v)) = P.eval x (X.act (i k) (y v))
    rw [P.translate,hy,hy,map_mul]
    rfl
  refine ⟨⟨_,hu⟩,?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  change P.eval 1 (y v) = f.val v
  rw [hy,map_one]
  rfl

/-- Compact Frobenius, for the actual continuous intertwiner space. -/
def reciprocity (hc : ∀ v, Continuous fun k ↦ T.act k v) :
    Hom i T X ≃ₗ[ℂ] Weight r η T :=
  LinearEquiv.ofBijective _ ⟨P.atOne_injective T,P.atOne_surjective T hc⟩
end Picture

end BMSZ.Theory.FineExterior
