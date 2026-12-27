import CombUnipotent.Cartans.RealParameterForget

/-! # Realizing simultaneous injections as embeddings into finite powers -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

namespace Copies

def power (τ : Representation ℂ G W) (E : Type) : Representation ℂ G (E → W) where
  toFun g :=
    { toFun := fun v e ↦ τ g (v e)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  map_one' := by
    ext v e
    change τ 1 (v e) = v e
    rw [map_one]
    rfl
  map_mul' g h := by
    ext v e
    change τ (g * h) (v e) = τ g (τ h (v e))
    rw [map_mul]
    rfl

variable (D : Copies ρ τ)

def embed : ρ.IntertwiningMap (power τ D.E) :=
  ⟨{ toFun := fun x e ↦ D.part e x
     map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
     map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ },
    fun _ ↦ LinearMap.ext fun _ ↦ funext fun e ↦ (D.part e).isIntertwining _ _ _ _⟩

theorem injective : Function.Injective D.embed :=
  fun x y h ↦ D.separates x y (congrFun h)

def sub (U : Submodule ℂ V) (Z : Submodule ℂ W) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U)
    (hZ : ∀ g, ∀ x ∈ Z, τ g x ∈ Z) (h : ∀ e, ∀ x ∈ U, D.part e x ∈ Z) :
    Copies (ρ.subrepresentation U hU) (τ.subrepresentation Z hZ) where
  E := D.E
  part e := ⟨(D.part e).toLinearMap.restrict (h e), fun g ↦ LinearMap.ext fun x ↦
    Subtype.ext ((D.part e).isIntertwining _ _ g x)⟩
  separates _ _ he := Subtype.ext (D.separates _ _ fun e ↦ congrArg Subtype.val (he e))

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
  {σ : Representation ℂ G Z}

def comp (F : Copies τ σ) : Copies ρ σ where
  E := D.E × F.E
  part e := (F.part e.2).comp (D.part e.1)
  separates x y h := D.separates x y fun e ↦ F.separates _ _ fun f ↦ h (e,f)

end Copies

end BMSZ.Counting.Continuation.Wall
