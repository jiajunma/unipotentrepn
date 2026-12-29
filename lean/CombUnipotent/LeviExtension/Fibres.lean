import CombUnipotent.LeviExtension.Multiples

/-! # The ideal layers and their actual point fibres -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis.SectionTen.Moment Module
open scoped Classical

variable {A B M N : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
    [AddCommGroup N] [Module ℂ N] [Module B N] [IsScalarTower ℂ B N]
    {φ : A →ₐ[ℂ] B} {e : M ≃ₗ[ℂ] N}

namespace Descent
variable (h : Descent φ e)
include h

/-- The quotient for the inverse image of an ideal is canonically
the quotient by that ideal in the original module. -/
def onQuotient (J : Ideal B) :
    (M ⧸ multiple M (J.comap φ.toRingHom)) ≃ₗ[ℂ] N ⧸ multiple N J :=
  Submodule.Quotient.equiv ((multiple M (J.comap φ.toRingHom)).restrictScalars ℂ)
    ((multiple N J).restrictScalars ℂ) e
    (h.transport _ J (Ideal.map_comap_of_surjective _ h.onto _))

theorem quotient_compatible (J : Ideal B) : Descent φ (h.onQuotient J) := by
  refine ⟨h.onto,?_⟩
  intro a y
  obtain ⟨x,rfl⟩ := (multiple M (J.comap φ.toRingHom)).mkQ_surjective y
  exact congrArg (multiple N J).mkQ (h.compatible a x)

def onLayer (J : Ideal B) (n : ℕ) :
    Layer M (J.comap φ.toRingHom) n ≃ₗ[ℂ] Layer N J n :=
  (h.power_compatible J n).onQuotient J

theorem layer_compatible (J : Ideal B) (n : ℕ) : Descent φ (h.onLayer J n) :=
  (h.power_compatible J n).quotient_compatible J

/-- In particular this applies to the maximal ideal of any open point. -/
def onFibre (J m : Ideal B) (n : ℕ) :
    (Layer M (J.comap φ.toRingHom) n ⧸ multiple (Layer M (J.comap φ.toRingHom) n) (m.comap φ.toRingHom)) ≃ₗ[ℂ]
    Layer N J n ⧸ multiple (Layer N J n) m :=
  (h.layer_compatible J n).onQuotient m

theorem fibre_rank (J m : Ideal B) (n : ℕ) :
    finrank ℂ (Layer M (J.comap φ.toRingHom) n ⧸ multiple (Layer M (J.comap φ.toRingHom) n) (m.comap φ.toRingHom)) =
      finrank ℂ (Layer N J n ⧸ multiple (Layer N J n) m) :=
  (h.onFibre J m n).finrank_eq

end Descent

end BMSZ.Theory.LeviExtension
