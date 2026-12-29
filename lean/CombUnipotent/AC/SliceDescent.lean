import CombUnipotent.AC.SliceAlgebra

/-! # Descent of the ambient module and the ideal-power condition -/

noncomputable section
namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {M : Type} [AddCommGroup M] [Module ℂ M]

variable [Module (Poly V) M]

omit [Module ℂ M] in
theorem torsion (h : Mixed.OnSlice Q M) :
    Module.IsTorsionBySet (Poly V) M (vanish Q) :=
  fun x p ↦ Module.mem_annihilator.mp (h _ p.prop) x

/-- The action is unchanged on polynomial representatives. -/
theorem descends [IsScalarTower ℂ (Poly V) M] (h : Mixed.OnSlice Q M) :
    ∃ _ : Module (RingOf Q) M, IsScalarTower (Poly V) (RingOf Q) M ∧
      IsScalarTower ℂ (RingOf Q) M ∧ ∀ p : Poly V, ∀ x : M, restrict Q p • x = p • x := by
  have ht := torsion h
  exact ⟨ht.module,ht.isScalarTower,ht.isScalarTower,ht.mk_smul⟩

section
omit [Module ℂ M]
variable [Module (RingOf Q) M] [IsScalarTower (Poly V) (RingOf Q) M]

theorem acts (p : Poly V) (x : M) : restrict Q p • x = p • x :=
  IsScalarTower.algebraMap_smul (RingOf Q) p x

theorem on_slice (Q : ClassicalSpace V) (M : Type) [AddCommGroup M] [Module (Poly V) M]
    [Module (RingOf Q) M] [IsScalarTower (Poly V) (RingOf Q) M] : Mixed.OnSlice Q M := by
  intro p hp
  apply Module.mem_annihilator.mpr
  intro x
  rw [← acts (Q := Q),show restrict Q p = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hp]
  exact zero_smul (RingOf Q) x

theorem finite_iff :
    Module.Finite (Poly V) M ↔ Module.Finite (RingOf Q) M := by
  constructor
  · intro h
    exact Module.Finite.of_restrictScalars_finite (Poly V) (RingOf Q) M
  intro h
  exact Module.Finite.trans (RingOf Q) M

theorem annihilator :
    (Module.annihilator (RingOf Q) M).comap (restrict Q).toRingHom =
      Module.annihilator (Poly V) M := by
  ext p
  rw [Ideal.mem_comap,Module.mem_annihilator,Module.mem_annihilator]
  change (∀ x : M, restrict Q p • x = 0) ↔ _
  simp only [acts]

/-- Equality for each exponent, including zero. The ambient ideal
may be the radical orbit ideal or any other ideal. -/
theorem power_iff (I : Ideal (Poly V)) (n : ℕ) :
    power M (I.map (restrict Q).toRingHom) n = ⊥ ↔ power M I n = ⊥ := by
  rw [Cycle.power_iff,Cycle.power_iff,← Ideal.map_pow,Ideal.map_le_iff_le_comap,annihilator]

end

end BMSZ.AC.Affine
