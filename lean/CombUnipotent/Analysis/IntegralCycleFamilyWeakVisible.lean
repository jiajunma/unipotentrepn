import CombUnipotent.Analysis.IntegralCycleFamilyWeakActual

/-! # Visibility on every good filtration by support comparison -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

section

variable {V X H K I : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [SeparatingDual ℂ X]
  [Group H] [Group K] [Fintype I] {P : Paths V H I}
  {i : K →* H} {t : H → X →L[ℂ] X} {F G : Layers V X}

/-- The support is independent of the chosen good filtration. The
comparison of the two filtrations transports annihilation by powers. -/
theorem support_le (hF : Layers.Good P i t F) (hG : Layers.Good P i t G) :
    Module.support (Poly V) F.Gr ⊆ Module.support (Poly V) G.Gr := by
  intro z hz
  have := hG.good
  rw [Module.support_eq_zeroLocus,PrimeSpectrum.mem_zeroLocus]
  let I₀ := Module.annihilator (Poly V) G.Gr
  have hi : power G.Gr I₀ 1 = ⊥ := Cycle.power_iff.mpr (by rw [pow_one])
  obtain ⟨m,hm⟩ := Layers.compare_nilpotent (hF.act_eq hG) hi hF hG
  intro p hp
  exact z.isPrime.mem_of_pow_mem m
    ((Cycle.power_iff.mp hm).trans (Module.annihilator_le_of_mem_support hz)
      (Ideal.pow_mem_pow hp m))

theorem support_eq (hF : Layers.Good P i t F) (hG : Layers.Good P i t G) :
    Module.support (Poly V) F.Gr = Module.support (Poly V) G.Gr :=
  Set.Subset.antisymm (support_le hF hG) (support_le hG hF)

end

variable {A : ClassicalGroup} (d : A.CoverData) (xs : DualPart)

/-- A nonzero weak value gives a point of the orbit in the support
of every good filtration of the same analytic action. -/
theorem visible :
    (actual d xs).Visible (A.native.paths d.finite) A.native.K.subtype xs := by
  rintro X _ _ _ _ _ ⟨t,v,rfl,hv,rfl⟩ G hG hn
  have := hv.2.1.dual
  obtain ⟨F,hF,h⟩ := ranks d hv
  obtain ⟨z,hz,hp⟩ := (orbitRanks A.space xs).visible _ h hn
  exact ⟨z,hz,support_le hF hG hp⟩

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
