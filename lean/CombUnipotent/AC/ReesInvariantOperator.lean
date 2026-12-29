import CombUnipotent.AC.SliceEquivariant

/-! # Invariant polynomial operators commute with the full compact action
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q}
    {M : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] {v : G → M →+ M}
    (d : Compatible s v) (h : Mixed.OnSlice Q M)

/-- Multiplication on the polynomial module, regarded as a complex linear map. -/
def multiply (M : Type) [AddCommGroup M] [Module (Poly V) M] [Module ℂ M]
    [IsScalarTower ℂ (Poly V) M] (p : Poly V) : End ℂ M :=
  (p • (LinearMap.id : End (Poly V) M)).restrictScalars ℂ

include h in
theorem invariant_commutes (p : Poly V)
    (hi : ∀ (g : V ≃ₗ[ℂ] V) y, ev (g.conj y) p = ev y p) (g : G) :
    Commute (multiply M p) (Affine.rep d g) := by
  have hm := h (MvPolynomial.rename (conjugate (s.rep g⁻¹)) p - p) (by
    intro x _
    rw [map_sub,conjugate_eval,hi,sub_self])
  apply LinearMap.ext
  intro x
  change p • v g x = v g (p • x)
  rw [d.semi]
  have he := Module.mem_annihilator.mp hm (v g x)
  rw [sub_smul,sub_eq_zero] at he
  exact he.symm

end BMSZ.AC.Rees
