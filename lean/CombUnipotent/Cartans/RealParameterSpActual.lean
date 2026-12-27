import CombUnipotent.Cartans.RealParameterSpProjection

/-! # The covering group over an actual Cartan subgroup -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Meta
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {t k : ℕ} {A : Type} [Fintype A]

open RealMatrix Regular Standard FormData Lines Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)}
  (p : Standard.Position C H (Chart.realSympl t k A))
local notation "B" => Chart.realSympl t k A

private def line : H × ℂˣ →* ℂ := (Units.coeHom ℂ).comp (MonoidHom.snd _ _)

def above : Subgroup (H × ℂˣ) :=
  (line (H := H) * line).eqLocus (((factor t k A).comp p.torus.toMonoidHom).comp
    (MonoidHom.fst _ _))

theorem membership (x : H × ℂˣ) :
    x ∈ above p ↔ x.2.val * x.2.val = factor t k A (p.torus x.1) := Iff.rfl

theorem compact_model [FiniteDimensional ℂ V] (x : H × ℂˣ) :
    x ∈ above p ↔ x.2.val * x.2.val =
      LinearMap.det (Analysis.Symplectic.OrthogonalSum.positive C
        ⟨(p.torus.symm (projected (p.torus x.1))).val,(projected_compact p _).1⟩) := by
  rw [membership,compact_determinant]

def read (x : above p) : Meta.Torus t k A :=
  ⟨(p.torus x.val.1,x.val.2.val),x.property⟩

theorem read_injective : Function.Injective (read p) := by
  intro x y h
  have he := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (p.torus.injective (congrArg Prod.fst he))
    (Units.ext (congrArg Prod.snd he)))

theorem read_surjective : Function.Surjective (read p) := by
  intro z
  let x : H × ℂˣ := (p.torus.symm (project t k A z),Units.mk0 _ (phase_ne z))
  have he : p.torus x.1 = project t k A z := p.torus.apply_symm_apply _
  have hx : x ∈ above p := by rw [membership,he]; exact phase_sq z
  exact ⟨⟨x,hx⟩,Subtype.ext (Prod.ext he rfl)⟩

def aboveEquiv : above p ≃* Meta.Torus t k A :=
  { Equiv.ofBijective (read p) ⟨read_injective p,read_surjective p⟩ with
    map_mul' _ _ := Subtype.ext (Prod.ext (map_mul p.torus _ _) rfl) }

theorem read_apply (x : above p) :
    project t k A (aboveEquiv p x) = p.torus x.val.1 ∧
    phase t k A (aboveEquiv p x) = x.val.2.val := ⟨rfl,rfl⟩

end BMSZ.Counting.CartanSp.Meta
