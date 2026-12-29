import CombUnipotent.AC.SymbolFractions
import CombUnipotent.AC.SymbolCokernel

/-! # Localized comparison for the associated graded of a filtered cokernel -/

noncomputable section
namespace BMSZ.AC.Filtered
open Module
open scoped Classical

variable {k X Y Z : Type} [CommRing k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  {F : Levels k X} {G : Levels k Y} {J : Levels k Z}

open LocalizedModule

/-- The map on fractions, linear over the localized symbol ring. -/
def fractionMap {B M N : Type} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (S : Submonoid B) (f : M →ₗ[B] N) :
    LocalizedModule S M →ₗ[Localization S] LocalizedModule S N where
  toFun := IsLocalizedModule.map S (mkLinearMap S M) (mkLinearMap S N) f
  map_add' := map_add _
  map_smul' := by
    intro r x
    obtain ⟨b,t,rfl⟩ := IsLocalization.exists_mk'_eq S r
    induction x using LocalizedModule.induction_on with
    | _ m s =>
      rw [RingHom.id_apply,← Localization.mk_eq_mk',LocalizedModule.mk_smul_mk,
        IsLocalizedModule.map_LocalizedModules,IsLocalizedModule.map_LocalizedModules,
        LocalizedModule.mk_smul_mk,map_smul]

theorem fractionMap_mk {B M N : Type} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup N] [Module B N] (S : Submonoid B) (f : M →ₗ[B] N) (x : M) (s : S) :
    fractionMap S f (LocalizedModule.mk x s) = LocalizedModule.mk (f x) s :=
  IsLocalizedModule.map_LocalizedModules S f x s

variable (B : Type) [CommRing B] [Module B J.Gr] [Module B F.Gr] [Module B G.Gr]
  (i : Arrow J F) (d : Arrow F G) [Module B d.image.Gr]
variable {B i d} (P : Compatible B i d) (S : Submonoid B)

theorem Compatible.clear_of_exact
    (he : Function.Exact (fractionMap S P.prevMap) (fractionMap S P.nextMap)) :
    Arrow.Clears i d S := by
  intro c
  obtain ⟨s,x,hx⟩ := cycle_denominator S P.prevMap P.nextMap he c.val c.prop
  exact ⟨s,x,hx⟩

/-- K3 with only lifts of the individual denominators. -/
theorem symbol_cokernel_of_lifts (h : ∀ x, d.base (i.base x) = 0)
    (ha : ∀ s : S, Nonempty (d.Lifts (s : B)))
    (he : Function.Exact (fractionMap S P.prevMap) (fractionMap S P.nextMap)) :
    Function.Bijective (fractionMap S P.comparison) :=
  localized_bijective S P.comparison P.comparison_onto
    (P.coker_torsion S h ha (P.clear_of_exact S he))

/-- K3 of the proof companion. The homogeneous representatives need
only span the commutative symbol ring additively. No bound on the
orders of the shift torsion or finite generation is required. -/
theorem symbol_cokernel_of_first_homology (h : ∀ x, d.base (i.base x) = 0)
    (ha : AddSubmonoid.closure {b : B | d.Homogeneous b} = ⊤)
    (he : Function.Exact (fractionMap S P.prevMap) (fractionMap S P.nextMap)) :
    Function.Bijective (fractionMap S P.comparison) :=
  symbol_cokernel_of_lifts P S h (fun s ↦ d.lifts_of_spanning ha s.val) he

/-- The isomorphism has the original class formula, including the
actual map on the shifted integer filtration. -/
theorem symbol_isomorphism (h : ∀ x, d.base (i.base x) = 0)
    (ha : AddSubmonoid.closure {b : B | d.Homogeneous b} = ⊤)
    (he : Function.Exact (fractionMap S P.prevMap) (fractionMap S P.nextMap)) :
    ∃ e : LocalizedModule S P.Coker ≃ₗ[Localization S] LocalizedModule S d.image.Gr,
      ∀ x s, e (LocalizedModule.mk (P.nextMap.range.mkQ (G.symbol x)) s) =
        LocalizedModule.mk (d.image.symbol (d.projection.lift x)) s :=
  ⟨LinearEquiv.ofBijective _ (symbol_cokernel_of_first_homology P S h ha he),
    fun x s ↦ fractionMap_mk S P.comparison (P.nextMap.range.mkQ (G.symbol x)) s⟩

end BMSZ.AC.Filtered
