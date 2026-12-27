import CombUnipotent.Analysis.BalancedVacuumPower

/-! # Polar decomposition with an explicit continuous positive path -/

noncomputable section
namespace BMSZ.ClassicalSpace
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {n : ℕ} {a : C.realGroup}

def PositiveDiagonal.diagonal (D : PositiveDiagonal a n) (t : ℝ) :
    PositiveDiagonal (D.power t) n where
  b := D.b
  d i := D.d i ^ t
  pos i := Real.rpow_pos_of_pos (D.pos i) _
  eigen := D.scale_basis t

variable (C)

/-- The compact factor is determined by the square root and its reversal. -/
theorem compact_of_square (g b : C.realGroup)
    (hs : b * b = C.polarGram g)
    (hi : C.inverter * b * C.inverter⁻¹ = b⁻¹) :
    (g * b⁻¹).val ∈ C.compactGroup := by
  have hg : C.inverter * g = g * C.inverter * b * b := by
    rw [mul_assoc (g * C.inverter), hs]
    simp [polarGram, mul_assoc]
  rw [mul_inv_eq_iff_eq_mul] at hi
  have h : C.inverter * (g * b⁻¹) = (g * b⁻¹) * C.inverter := by
    rw [← mul_assoc, hg, mul_inv_cancel_right, mul_assoc, hi, mul_assoc]
  exact ⟨(g * b⁻¹).property, fun x ↦ congrArg (fun u : C.realGroup ↦ u.val x) h⟩

theorem polar_decomposition [FiniteDimensional ℂ V] (g : C.realGroup) :
    ∃ (k : C.realGroup) (b : ℝ → C.realGroup),
      k.val ∈ C.compactGroup ∧ g = k * b 1 ∧ b 0 = 1 ∧
      (∀ t, C.inverter * b t * C.inverter⁻¹ = (b t)⁻¹) ∧
      (∀ t, Nonempty (PositiveDiagonal (b t) (Module.finrank ℂ V))) ∧
      ∀ x (f : V →ₗ[ℂ] ℂ), Continuous fun t ↦ f ((b t).val x) := by
  obtain ⟨e,d,hd,he⟩ := C.polar_spectrum g
  let D : PositiveDiagonal (C.polarGram g) (Module.finrank ℂ V) := ⟨e,d,hd,he⟩
  let b : ℝ → C.realGroup := fun t ↦ D.power (t/2)
  have hi (t) : C.inverter * b t * C.inverter⁻¹ = (b t)⁻¹ :=
    D.power_conj (C.inverter_conj _ (C.polarGram_symmetric g)) _
  refine ⟨g * (b 1)⁻¹,b,C.compact_of_square g _ D.power_square (hi 1),
    (inv_mul_cancel_right _ _).symm,?_,hi,fun t ↦ ⟨D.diagonal (t/2)⟩,fun x f ↦ ?_⟩
  · simp only [b, zero_div, D.power_zero]
  · exact (D.power_continuous x f).comp (continuous_id.div_const 2)

/-- Identifying an abstract group with the full group of real isometries.
Only the implication from continuous matrix entries to continuous curves
is needed for the radial paths. -/
structure MatrixModel (G : Type*) [Group G] [TopologicalSpace G] where
  rep : G ≃* C.realGroup
  path : ∀ p : ℝ → G,
    (∀ x (f : V →ₗ[ℂ] ℂ), Continuous fun t ↦ f ((rep (p t)).val x)) → Continuous p

namespace MatrixModel
variable {C} {G : Type*} [Group G] [TopologicalSpace G] (R : C.MatrixModel G)

def compact : Subgroup G :=
  C.compactGroup.comap (C.realGroup.subtype.comp R.rep.toMonoidHom)

theorem mem_compact (g : G) : g ∈ R.compact ↔ (R.rep g).val ∈ C.compactGroup :=
  Iff.rfl

def L : R.compact :=
  ⟨R.rep.symm C.inverter, by
    rw [R.mem_compact, R.rep.apply_symm_apply]
    exact C.inverter_compact⟩

theorem rep_L : R.rep R.L = C.inverter := R.rep.apply_symm_apply _

theorem radial [FiniteDimensional ℂ V] (g : G) :
    ∃ (k : R.compact) (b : ℝ → G), g = (k:G) * b 1 ∧ b 0 = 1 ∧
      (∀ t, (R.L:G) * b t * (R.L:G)⁻¹ = (b t)⁻¹) ∧
      (∀ t, Nonempty (PositiveDiagonal (R.rep (b t)) (Module.finrank ℂ V))) ∧
      Continuous b := by
  obtain ⟨k,b,hk,hg,h₀,hi,hd,hb⟩ := C.polar_decomposition (R.rep g)
  have hm : R.rep.symm k ∈ R.compact := by rwa [R.mem_compact, R.rep.apply_symm_apply]
  refine ⟨⟨_,hm⟩,fun t ↦ R.rep.symm (b t),?_,?_,fun t ↦ ?_,fun t ↦ ?_,R.path _ ?_⟩
  · change g = R.rep.symm k * R.rep.symm (b 1)
    rw [← map_mul, ← hg, R.rep.symm_apply_apply]
  · simp only [h₀, map_one]
  · apply R.rep.injective
    simp only [map_mul, map_inv, R.rep_L, R.rep.apply_symm_apply, hi t]
  · rw [R.rep.apply_symm_apply]
    exact hd t
  · intro x f
    simp only [R.rep.apply_symm_apply]
    exact hb x f

end MatrixModel
end BMSZ.ClassicalSpace
