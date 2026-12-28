import CombUnipotent.Theory.SiegelSeedShear

/-! # Polar powers stay inside the Levi subgroup -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

namespace Frame
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} (D : Frame C)
open Real (exp)

theorem invLX {x : V} (hx : x ∈ D.X) : C.inverter.val.symm x ∈ D.Y := by
  have h : C.inverter.val.symm x = C.d • C.L x := by
    apply C.inverter.val.injective
    rw [LinearEquiv.apply_symm_apply]
    change x = C.L (C.d • C.L x)
    rw [map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]
  rw [h]
  exact D.Y.smul_mem _ (D.LX hx)

theorem invLY {x : V} (hx : x ∈ D.Y) : C.inverter.val.symm x ∈ D.X := by
  obtain ⟨v,hv,rfl⟩ := hx
  change C.inverter.val.symm (C.inverter.val v) ∈ D.X
  rwa [LinearEquiv.symm_apply_apply]

theorem gram [FiniteDimensional ℂ V] {g : C.realGroup} (hg : D.Levi g) :
    D.Levi (C.polarGram g) := by
  constructor
  · intro v hv
    exact D.invLY (hg.2.inv _ (D.LX (hg.1 v hv)))
  · intro v hv
    exact D.invLX (hg.1.inv _ (D.LY (hg.2 v hv)))

theorem powers {g : C.realGroup} (hg : D.Levi g) {n : ℕ} (B : PositiveDiagonal g n)
    (t : ℝ) : D.Levi (B.power t) := by
  have h : D.proj.comp (B.scale t) = (B.scale t).comp D.proj := by
    apply B.b.ext
    intro i
    have hi : g.val (D.proj (B.b i)) = (B.d i : ℂ) • D.proj (B.b i) := by
      rw [← D.commute hg,B.eigen,map_smul]
    rw [LinearMap.comp_apply,LinearMap.comp_apply,B.scale_basis,map_smul,B.scale_eigen _ _ _ hi]
  exact D.of_commute (fun v ↦ DFunLike.congr_fun h v)

theorem polar [FiniteDimensional ℂ V] {g : C.realGroup} (hg : D.Levi g) :
    ∃ B : PositiveDiagonal (C.polarGram g) (finrank ℂ V),
      (g * (B.power (1/2))⁻¹).val ∈ C.compactGroup ∧
      (∀ t, D.Levi (B.power t)) ∧
      (∀ t, C.inverter * B.power t * C.inverter⁻¹ = (B.power t)⁻¹) := by
  obtain ⟨e,a,ha,he⟩ := C.polar_spectrum g
  let B : PositiveDiagonal (C.polarGram g) (finrank ℂ V) := ⟨e,a,ha,he⟩
  have hi := B.power_conj (C.inverter_conj _ (C.polarGram_symmetric g))
  exact ⟨B,C.compact_of_square g _ B.power_square (hi _),D.powers (D.gram hg) B,hi⟩

end Frame

end BMSZ.Theory.SiegelSeed
