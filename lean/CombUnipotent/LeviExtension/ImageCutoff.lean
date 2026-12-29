import CombUnipotent.Analysis.IntegralGoodWeak

/-! # The same orbit ideal power on a graded quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical

variable {R : Type*} [CommRing R]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A graded quotient inherits the same power of the orbit ideal. -/
theorem image_cutoff (p : M →ₗ[R] N) (hp : Function.Surjective p)
    {I : Ideal R} {n : ℕ} (hn : power M I n = ⊥) : power N I n = ⊥ := by
  have eq : (power M I n).map p = power N I n := by
    rw [power, power, Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hp]
  rw [← eq, hn, Submodule.map_bot]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
  {E F : Type*} [AddCommGroup E] [Module (Poly V) E] [Module ℂ E]
  [IsScalarTower ℂ (Poly V) E] [AddCommGroup F] [Module (Poly V) F]
  [Module ℂ F] [IsScalarTower ℂ (Poly V) F] [IsNoetherian (Poly V) F]

/-- Take ranks on the quotient without identifying them with the ranks of
the original module. Any source cutoff works on the quotient. -/
theorem reading_on_quotient (O : OrbitRanks V xs) {a : SYD.Cycle} (h : O.reads E a)
    (p : E →ₗ[Poly V] F) (hp : Function.Surjective p) :
    ∃ b, O.reads F b := by
  obtain ⟨n,hn,_⟩ := h
  refine ⟨O.weak F n,n,image_cutoff p hp hn,?_,rfl⟩
  intro j _
  have : Module.Finite (Poly V) (power F O.ideal j) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  infer_instance

end BMSZ.Theory.LeviExtension
