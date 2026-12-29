import CombUnipotent.LeviExtension.AxisInclusion

/-! # Compatibility of the two axis identifications with operators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Module

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {s t : R} {A L : Submodule R M}

namespace Punctured

/-- Restrict a coefficient-linear operator to the given parameter. -/
def specialize (t : R) (D : End R M) : End R (M ⧸ multiples t M) :=
  (multiples t M).mapQ _ D <| by
    rintro _ ⟨x,rfl⟩
    exact ⟨D x,(map_smul D t x).symm⟩

theorem natural (t : R) (D : End R M) (hd : ∀ x ∈ L, D x ∈ L)
    (x : L ⧸ multiples t L) :
    inclusion t L (specialize t (D.restrict hd) x) = specialize t D (inclusion t L x) := by
  obtain ⟨y,rfl⟩ := (multiples t L).mkQ_surjective x
  rfl

theorem equivalence_natural (h : Covers s t L) (D : End R M) (hd : ∀ x ∈ L, D x ∈ L)
    (x : LocalizedModule (Submonoid.powers s) (L ⧸ multiples t L)) :
    equivalence h (away s (specialize t (D.restrict hd)) x) =
      away s (specialize t D) (equivalence h x) := by
  change away s (inclusion t L) _ = away s _ (away s (inclusion t L) x)
  induction x using LocalizedModule.induction_on with
  | _ x a => simp only [away,LocalizedModule.map_mk,natural]

end Punctured

open Punctured

/-- For any enlargement supplied by lifts of the compact generators of
the other fibre, both punctured maps are isomorphisms. -/
theorem axes_of_generation (hA : Covers s t A) (h : A ≤ L) (hL : Covers t s L) :
    Function.Bijective (away s (inclusion t L)) ∧
    Function.Bijective (away t (inclusion s L)) ∧
    Function.Injective (cleaned (hA.enlarge h).agree) ∧
    Function.Injective (cleaned hL.agree) :=
  ⟨bijective_away (hA.enlarge h).agree,bijective_away hL.agree,
    cleaned_injective (hA.enlarge h).agree,cleaned_injective hL.agree⟩

end BMSZ.Theory.LeviExtension
