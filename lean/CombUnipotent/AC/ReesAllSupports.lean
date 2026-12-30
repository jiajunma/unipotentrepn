import CombUnipotent.AC.ReesFiltrationValue

/-! # The actual closed support for every good filtration
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.Orbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} {s : Cover G Q}
    {U W : Type} [AddCommGroup U] [Module (Poly V) U]
    [AddCommGroup W] [Module (Poly V) W]

theorem symbol_equiv (e : U ≃ₗ[Poly V] W) : Symbols.support Q U = Symbols.support Q W := by
  have he : Module.annihilator (Poly V) U = Module.annihilator (Poly V) W := by
    ext p
    rw [Module.mem_annihilator,Module.mem_annihilator]
    constructor
    · intro h w
      obtain ⟨u,rfl⟩ := e.surjective w
      rw [← map_smul,h,map_zero]
    intro h u
    exact e.injective (by rw [map_smul,h,map_zero])
  unfold Symbols.support
  rw [he]

variable [FiniteDimensional ℂ V] {X : Type} [AddCommGroup X] [Module ℂ X] {N : HC s X}

theorem filtration_support_le (F T : HC.Filtration N) :
    Symbols.support Q F.levels.Gr ⊆ Symbols.support Q T.levels.Gr := by
  let I := Module.annihilator (Poly V) T.levels.Gr
  have hi : power T.levels.Gr I 1 = ⊥ :=
    Cycle.power_iff.mpr (by simpa only [pow_one] using (le_refl I))
  have he : T.levels.act = F.levels.act := funext fun u ↦ (T.agrees u).trans (F.agrees u).symm
  obtain ⟨m,hm⟩ := Good.transfer_power he T.good F.good hi
  intro x hx
  refine ⟨hx.1,fun f hf ↦ ?_⟩
  have hz := hx.2 _ (Cycle.power_iff.mp hm (Ideal.pow_mem_pow hf m))
  rw [map_pow] at hz
  exact IsNilpotent.eq_zero ⟨m,hz⟩

theorem filtration_support (F T : HC.Filtration N) :
    Symbols.support Q F.levels.Gr = Symbols.support Q T.levels.Gr :=
  Set.Subset.antisymm (filtration_support_le F T) (filtration_support_le T F)

end BMSZ.AC.Rees
