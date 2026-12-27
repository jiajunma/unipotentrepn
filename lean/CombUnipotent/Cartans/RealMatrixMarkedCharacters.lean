import CombUnipotent.Cartans.RealMatrixMarkedWedge
import CombUnipotent.Cartans.RealMatrixReadTorus

/-! # The character at every weight on the actual Cartan subgroup -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

variable {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

variable {ω : Volume C n} {x y : Marked ω e o} {f : V ≃ₗ[ℂ] V}

open RealTorus

def coordinate (a : Place C H t s r A) : a.Diagonalization (Diagonal t s r A) where
  weight := { toFun := Subtype.val, map_one' := rfl, map_mul' _ _ := rfl }
  injective := Subtype.val_injective
  image := by
    ext u
    exact ⟨fun ⟨z,hz⟩ ↦ hz ▸ z.property,fun hu ↦ ⟨⟨u,hu⟩,rfl⟩⟩

def Marked.character (x : Marked ω e o) (ν : B ⊕ G → ℤ) : x.group →* ℂ :=
  (x.param.family.atWeight ν).comp (coordinate x.place).torus.toMonoidHom

def Marked.sameCharacter (x y : Marked ω e o) (f : V ≃ₗ[ℂ] V) :=
  ∀ ν (h : x.group) (k : y.group), (∀ v, f (h.val v) = k.val (f v)) →
    y.character ν k = x.character ν h

theorem character_test :
    x.sameCharacter y f ↔ ∀ ν (u v : Diagonal t s r A),
      matrixOf (x.place.through y.place f) * Matrix.diagonal u.val =
        Matrix.diagonal v.val * matrixOf (x.place.through y.place f) →
      y.param.family.atWeight ν u = x.param.family.atWeight ν v := by
  constructor
  · intro hc ν u v
    obtain ⟨k,rfl⟩ := (coordinate y.place).torus.surjective u
    obtain ⟨h,rfl⟩ := (coordinate x.place).torus.surjective v
    intro hm
    exact hc ν h k (((coordinate x.place).transport (coordinate y.place) f h k).mpr
      ((FormData.intertwines_iff _ _ _).mp hm))
  · intro hc ν h k hm
    exact hc ν _ _ ((FormData.intertwines_iff _ _ _).mpr
      (((coordinate x.place).transport (coordinate y.place) f h k).mp hm))

end BMSZ.Counting.RealMatrix.TypeDModel
