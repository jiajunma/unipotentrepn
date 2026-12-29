import CombUnipotent.Analysis.NativeVacuumMotion
import CombUnipotent.Analysis.NativeNullMotion
import CombUnipotent.Analysis.IntegralFockLinearize

/-!
# Compact action on the chosen polynomial embedding

There is no choice of an algebraic cover. Restrict the inverse Howe
action to the actual polarization and use the given vacuum eigenvalue.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger

open Module MvPolynomial BMSZ.ClassicalSpace Heisenberg Symplectic
open OrbitFibre.Polarized

variable {ι V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = P.polarization Q)

include hi ho in
theorem pull_exists {g : W ≃ₗ[ℂ] W} {h : V ≃ₗ[ℂ] V}
    (hg : g ∈ P.complexK) (hh : h ∈ Q.complexK) :
    ∃ q : Module.End ℂ (ι → ℂ), ∀ z, β (q z) = howeAction (g⁻¹,h⁻¹) (β z) := by
  obtain ⟨l, hl⟩ := β.exists_leftInverse_of_injective hi
  let B := howeAction (g⁻¹,h⁻¹)
  refine ⟨l.comp (B.toLinearMap.comp β), fun z ↦ ?_⟩
  have hb : B (β z) ∈ LinearMap.range β := by
    rw [ho]
    apply (P.howeAction_mem_polarization_iff Q (P.complexK.inv_mem hg) (Q.complexK.inv_mem hh) _).mpr
    rw [← ho]
    exact LinearMap.mem_range_self β z
  obtain ⟨y, hy⟩ := hb
  change β (l (B (β z))) = B (β z)
  rw [← hy]
  exact congrArg β (DFunLike.congr_fun hl y)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {l : ℕ} {hd : P.IsHoweDual Q}
  {D : Adapted (P.howeSpace Q hd) l} {R : Fock.Oscillator P Q β}
  {φ : Pol ι →ₗ[ℂ] Model l}
  (h1 : φ 1 = Vacuum.vector l)
  (hφ : ∀ w p, φ (R.op w p) = op D w (φ p))

include hi ho h1 hφ in
theorem pull_action {g : P.realGroup} {h : Q.realGroup}
    (hg : g.val ∈ P.complexK) (hh : h.val ∈ Q.complexK)
    {q : Module.End ℂ (ι → ℂ)} (hq : ∀ z, β (q z) = howeAction (g.val⁻¹,h.val⁻¹) (β z))
    (T : Implementer l) (hT : ∀ x z, T.sym (Symplectic.point x z) =
      Symplectic.point (D.act (pair hd g h) x) z)
    {c : ℂ} (hv : T.op (Vacuum.vector l) = c • Vacuum.vector l) (p : Pol ι) :
    T.op (φ p) = c • φ (aeval (variablePull q) p) := by
  let B : Module.End ℂ (Pol ι) := c • (aeval (R := ℂ) (variablePull q)).toLinearMap
  have hb : Pull B q c := by
    intro z a
    change eval z (c • aeval (variablePull q) a) = _
    rw [← C_mul', map_mul, eval_C, pull_eval]
  have hinv (z) : howeAction (g.val,h.val) (β (q z)) = β z := by
    rw [hq]
    change howeAction (g.val,h.val) (howeAction ((g.val,h.val)⁻¹) (β z)) = _
    rw [map_inv]
    exact LinearEquiv.apply_symm_apply _ _
  rw [← PolynomialActions.linearize hi ho h1 hφ hg hh B hb hinv T hT hv]
  exact map_smul φ c _

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
