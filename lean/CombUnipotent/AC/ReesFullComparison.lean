import CombUnipotent.AC.ReesComparisonOnTerms
import CombUnipotent.AC.ReesTopReading
import CombUnipotent.AC.ReesSliceReading

/-! # Class equality on both loci and the complete integral comparison
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres

universe w

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ)
    (v : G →* Aˣ) (u : G →* Rˣ) (hu : ∀ g, σ (v g) = (u g : R))
    (p q : End A M) (h : Commute p q) [IsNoetherian A M]
    (hi : Function.Injective p) (hj : Function.Injective q)
    (hr : rationalDomain s v (ModuleCat.of A M))

variable [FiniteDimensional ℂ V]
    (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hi hj hu hr hc in
theorem complete_comparison
    (hk : killed σ.toRingHom (ModuleCat.of A (layer (p * q).range (p.range ⊓ q.range))))
    (ho : overZero σ.toRingHom hs (onSet ι (nilpotentPoints Q (finrank ℂ V)))
      (ModuleCat.of A (M ⧸ (p.range ⊔ q.range)))) :
    ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
      let X := atZero σ.toRingHom hs _ hx
      let Y := atZero σ.toRingHom hs _ hy
      withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) X ∧
      withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V)) Y ∧
      points ι X = points ι Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (nilpotentPoints Q (finrank ℂ V))) X Y ∧
      sameClass.{w} (withinSet ι (rationalDomain s u) (points ι X)) X Y ∧
      symbolSupport ι X = symbolSupport ι Y ∧
      ∀ xs : DualPart, symbolSupport ι X ⊆ shapeClosure Q xs →
        ∃ z : KGroup s xs, realizes s ι u xs X z ∧ realizes s ι u xs Y z := by
  obtain ⟨hx,hy,hf,hg,hn,hp,he⟩ :=
    comparison_on_terms.{w} s σ hs v u hu p q h hi hj hr ι hc hk ho
  have hsup := Set.Subset.antisymm
    (symbolSupport_mono ι _ hf.2.1 hg.2.1 hp.le)
    (symbolSupport_mono ι _ hg.2.1 hf.2.1 hp.ge)
  refine ⟨hx,hy,hf,hg,hp,hn,he,hsup,fun xs hxs ↦ ?_⟩
  obtain ⟨_,_,_,_,_,_,ht⟩ :=
    comparison_on_terms.{0} s σ hs v u hu p q h hi hj hr ι hc hk ho
  have hX := valid_on_support ι _ s u hc hf.2.1 hf.1 hxs
  have hY := valid_on_support ι _ s u hc hg.2.1 hg.1 (hsup.ge.trans hxs)
  have e := same_cycle ι _ s u hc _ hf.2.1 hg.2.1 hf.1 hg.1 hp ht hxs
  refine ⟨_,realizes_value s ι u xs _ hX,?_⟩
  rw [e]
  exact realizes_value s ι u xs _ hY

end BMSZ.AC.Rees
