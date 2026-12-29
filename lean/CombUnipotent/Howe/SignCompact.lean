import CombUnipotent.Howe.FiniteCompactExtension
import CombUnipotent.Howe.AlgebraicCompact

/-!
# Real compact actions across a change of vacuum exponent

For an arbitrary algebraic input, restrict the compact action with its
original vacuum normalization. A continuous character preserves local
finiteness and weak continuity. Extend the result to the next cover.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis Analysis.Polar.Lie Analysis.Symplectic
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Fock.Schrodinger Analysis.StarExact.Decay
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open Cycle.Stabilizer.SquareRoot PolynomialImage
open ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {m n : ℤ} (d : S.CoverData) (χ : UnitaryCharacter S.G)
  (M : HC (cover S.space S.sig.kind m) X)
  (hs : ClassicalCover (cover S.space S.sig.kind m))
  (ht : ClassicalCover (cover S.space S.sig.kind n))
  (c : RealMatrix (cover S.space S.sig.kind m) (ClassicalLift.compactLift d.standard.line))
  (e : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
  (hχ : ∀ g, χ.val g * χ.val g = 1)

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

def signedCompact : S.native.K →* Module.End ℂ X where
  toFun k := χ.val k.val • M.K (ClassicalLift.compactLift d.standard.line k)
  map_one' := by rw [Subgroup.coe_one,map_one,map_one,map_one,one_smul]
  map_mul' k l := by
    rw [Subgroup.coe_mul,map_mul,map_mul,map_mul]
    ext x
    simp only [LinearMap.smul_apply,mul_apply_eq_comp,map_smul,mul_smul]
    exact smul_comm _ _ _

theorem signedCompact_apply (k : S.native.K) (x : X) :
    signedCompact d χ M k x =
      χ.val k.val • M.K (ClassicalLift.compactLift d.standard.line k) x := rfl

include c in
theorem signedCompact_weak : weakContinuous (signedCompact d χ M) := by
  intro x l
  obtain ⟨a,b,h⟩ := M.reg.coefficient x l
  have hh := c.vacuum
  have hk := (hh.inv₀ (fun _ ↦ (cover S.space S.sig.kind m).vacuum_ne _)).mul
    ((continuous_eval _ c.continuous a).add (hh.mul (continuous_eval _ c.continuous b)))
  refine ((χ.cont.comp continuous_subtypeVal).mul hk).congr ?_
  intro k
  simp only [signedCompact_apply,map_smul,smul_eq_mul,Function.comp_apply,Pi.mul_apply,
    Pi.add_apply,Pi.inv_apply]
  congr 1
  exact (congrArg (fun z ↦ ((cover S.space S.sig.kind m).vacuum
    (ClassicalLift.compactLift d.standard.line k))⁻¹ * z)
      (h (ClassicalLift.compactLift d.standard.line k)).symm).trans
    (inv_mul_cancel_left₀ ((cover S.space S.sig.kind m).vacuum_ne _) _)

include c in
theorem signedCompact_finite (x : X) : FiniteDimensional ℂ (HarishChandra.orbit (signedCompact d χ M) x) := by
  have := Rational.compact_orbits (r := M.K) M.reg x
  apply Submodule.finiteDimensional_of_le
    (S₂ := HarishChandra.orbit (M.K.comp (cover S.space S.sig.kind m).realCompact.subtype) x)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact Submodule.smul_mem _ (χ.val k.val) (HarishChandra.mem_orbit
    (M.K.comp (cover S.space S.sig.kind m).realCompact.subtype)
    ⟨ClassicalLift.compactLift d.standard.line k,c.real k⟩ x)

include c e ht in
theorem signedCompact_extension :
    ∃! q : ClassicalLift.Points S →* Module.End ℂ X,
      Rational (cover S.space S.sig.kind n) q ∧
      ∀ k, q (ClassicalLift.compactLift d.standard.line k) = signedCompact d χ M k :=
  compact_extension S.dk e ht (ClassicalLift.compactLift_injective d) (lift_onto d n)
    (signedCompact d χ M) (signedCompact_weak d χ M c) (signedCompact_finite d χ M c)

end BMSZ.AC.HC
