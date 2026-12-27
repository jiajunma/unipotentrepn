import CombUnipotent.Analysis.IntegralCycleFamilyParabolicCollapse
import CombUnipotent.Orbit.PolynomialRank

/-! # Rank control on the Zariski closure of the induced locus -/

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

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {xs : DualPart} {o : Bool}
  {S : Set (Module.End ℂ W)} {T : Module.End ℂ V} {k : ℕ}

/-- A point of the parabolically induced locus up to moving the
isotropic flag. Only the Jordan ranks of the middle operator are retained. -/
def scalar_locus (C : ClassicalSpace V) (k : ℕ) (S : Set (Module.End ℂ W)) :
    Set (Module.End ℂ V) :=
  {T | T ∈ C.g ∧ ∃ P : Submodule ℂ V, C.Null P ∧ finrank ℂ P = k ∧
    (∀ v ∈ P, T v = 0) ∧ ∃ Y ∈ S, ∀ j, Levi.residualRank C T P j = powerRank Y j}

theorem below_closure {D : Set (Module.End ℂ V)} (hb : ∀ x ∈ D, Below x xs)
    (ht : T ∈ @closure _ (Zariski.topology (Module.End ℂ V)) D) : Below T xs := by
  let := Zariski.topology (Module.End ℂ V)
  intro j
  obtain ⟨p,hp,he,hl⟩ := Zariski.lower T j
  have hop : IsOpen {Y | p Y ≠ 0} := fun _ h ↦ ⟨p,hp,h,fun _ hy ↦ hy⟩
  obtain ⟨y,hy,hD⟩ := mem_closure_iff.mp ht _ hop (show p T ≠ 0 from he.symm ▸ one_ne_zero)
  exact (hl _ hy).trans (hb _ hD j)

theorem below_scalar (he : C.ε = if o then 1 else -1)
    (hp : 0 < k) (hx : Parity o xs) (hd : finrank ℂ V = xs.sum + 2*k)
    (hs : ∀ y ∈ S, Below y xs)
    (ht : T ∈ @closure _ (Zariski.topology (Module.End ℂ V)) (scalar_locus C k S)) :
    Below T (induce o k xs) := by
  refine below_closure ?_ ht
  rintro x ⟨hg,P,hn,hk,hv,y,hy,hr⟩
  have h : InducingFlag C x k xs P :=
    ⟨hn,hk,hv,fun j ↦ (hr j).trans_le (hs _ hy j)⟩
  exact h.below hg hd he hp hx

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
