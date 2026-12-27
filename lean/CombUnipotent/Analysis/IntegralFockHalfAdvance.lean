import CombUnipotent.Analysis.IntegralFockHalfLine
import CombUnipotent.Analysis.IntegralFockHalfReverse
import CombUnipotent.Analysis.IntegralFockDualReverse
import CombUnipotent.Analysis.IntegralFockGenerators
import CombUnipotent.Analysis.CompactVacuumCoordinates

/-! # The projective multiplier squared on any reversed real axis -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
open Module Symplectic OrthogonalSum Heisenberg

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {C : ClassicalSpace E} {G : Type*} [Group G] [TopologicalSpace G]
  (A : Canonical.Action G l) (f : G → C.realGroup)

def factor (g : G) : ℂ :=
  (A.lift g).value ^ 2 * LinearMap.det (block (f g))

theorem nonzero (g : G) : factor A f g ≠ 0 := by
  obtain ⟨t,ht,e⟩ := A.pos g
  unfold factor
  rw [e]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne')) (det_ne_zero _)

omit [FiniteDimensional ℂ E] in
theorem factor_compact (g : G) (h : (A.lift g).UnitaryFrame) :
    factor A f g = LinearMap.det (block (f g)) := by
  rw [factor,Implementer.value,A.fixed _ h,unit,one_pow,one_mul]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {hd : P.IsHoweDual Q}
  {D : Adapted (P.howeSpace Q hd) l}

theorem vacuum {T : Line D} (R : Line.Reflection T) : T.Derives (Vacuum.vector l) := by
  let F := Two.Fock.coordinates D
  let β := (P.polarization Q).subtype.comp F.toLinearMap
  have hi : Function.Injective β := Subtype.val_injective.comp F.injective
  have ho : LinearMap.range β = P.polarization Q := by
    unfold β
    rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top,
      Submodule.range_subtype]
  have h : Chart P Q ((P.bilAdjoint Q).comp β) β :=
    ⟨hd,fun z ↦ (F z).property,hi,fun _ ↦ rfl⟩
  obtain ⟨R₀⟩ := Fock.Oscillator.exists_oscillator h
  exact Line.derives_vacuum R₀ (LinearMap.ker_eq_bot.mpr hi) ho (R.normalized rfl rfl)

theorem advance (f : G → (P.howeSpace Q hd).realGroup) (g b : G)
    (h : ∀ x z, (A.lift g).sym (Symplectic.point x z) = Symplectic.point (D.act (f g) x) z)
    {T : Line D} (R : Line.Reflection T) (u : ℝ) (hu : T.move u = A.lift b)
    (hv : f (g*b) = f g * T.phase u) :
    (A.phase g b : ℂ)^2 * factor A f (g*b) = factor A f g := by
  have h₀ := constant D rfl rfl (f g) (A.lift g) h T R.law (vacuum R) u
  have he := ((A.lift b).trans (A.lift g)).value_smul (A.lift (g*b)) (A.phase_spec g b)
  rw [← hv,hu,he,mul_pow,mul_assoc] at h₀
  exact h₀

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
