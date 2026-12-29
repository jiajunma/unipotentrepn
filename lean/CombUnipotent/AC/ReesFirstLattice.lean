import CombUnipotent.AC.ReesFibreClass
import CombUnipotent.AC.ReesAtZero

/-! # The actual lattice after one reduction and removal of power torsion
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M) (h : Commute p q)

/-- Reduce by the second operator and retain a lattice for the first. -/
def firstLattice : ModuleCat.{0} A :=
  ModuleCat.of A ((M ⧸ q.range) ⧸ torsion (onAxis p q h))

def firstProjection : M →ₗ[A] firstLattice p q h :=
  (torsion (onAxis p q h)).mkQ.comp q.range.mkQ

theorem first_onto : Function.Surjective (firstProjection p q h) :=
  (torsion (onAxis p q h)).mkQ_surjective.comp q.range.mkQ_surjective

theorem first_zero (x : M) :
    firstProjection p q h x = 0 ↔ ∃ n : ℕ, (p ^ n) x ∈ q.range := by
  change (torsion (onAxis p q h)).mkQ (q.range.mkQ x) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact (quotient_torsion p _ (fun {_} hx ↦ range_stable p q h _ hx) x).trans
    (saturation_mem p q.range (fun _ hx ↦ range_stable p q h _ hx) x)

/-- Action of the remaining parameter on the saturated lattice. -/
def firstParameter : End A (firstLattice p q h) := clean (onAxis p q h)

theorem first_regular : Function.Injective (firstParameter p q h) :=
  clean_injective (onAxis p q h)

theorem first_smul (a : A) (ha : ∀ x, p x = a • x) (l : firstLattice p q h) :
    firstParameter p q h l = a • l := by
  obtain ⟨x,rfl⟩ := first_onto p q h l
  change firstProjection p q h (p x) = _
  rw [ha,map_smul]

theorem first_annihilator (a : A) (ha : ∀ x : M, a • x ∈ q.range) :
    ∀ l : firstLattice p q h, a • l = 0 := by
  intro l
  obtain ⟨x,rfl⟩ := first_onto p q h l
  rw [← map_smul,first_zero]
  exact ⟨0,by simpa using ha x⟩

end BMSZ.AC.Rees
