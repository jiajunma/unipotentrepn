import CombUnipotent.AC.ReesNilpotentComparison
import CombUnipotent.AC.ReesSliceReading

/-! # Integral top cycle classes of the two iterated specializations
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ)
    (v : G → Aˣ) (u : G →* Rˣ) (hu : ∀ g, σ (v g) = (u g : R))
    (p q : End A M) (h : Commute p q) [IsNoetherian A M]
    (hi : Function.Injective p) (hj : Function.Injective q)
    (hr : rationalDomain s v (ModuleCat.of A M))

variable [FiniteDimensional ℂ V]
    (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))
    (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)
    (hk : ∀ z : A, σ z = 0 → ∃ c d : A, z = c * a + d * b)
    {n : ℕ} (ho : overZero σ.toRingHom hs (onSet ι (nilpotentPoints Q n))
      (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))))

include hi hj hu hr hc ha hb hk ho in
/-- The closed bound need only hold on the first *final* fibre.
The unsaturated origin may have strictly larger support. -/
theorem top_specialization :
    ∃ (hx : killed σ.toRingHom (finalFibre p q h)) (hy : killed σ.toRingHom (finalFibre q p h.symm)),
      let X := atZero σ.toRingHom hs _ hx
      let Y := atZero σ.toRingHom hs _ hy
      symbolSupport ι X = symbolSupport ι Y ∧
      ∀ xs : DualPart, symbolSupport ι X ⊆ shapeClosure Q xs →
        validAt (ambient ι) u (Mixed.classes s xs) X ∧
        validAt (ambient ι) u (Mixed.classes s xs) Y ∧
        cycleValue (ambient ι) u (Mixed.classes s xs) X =
          cycleValue (ambient ι) u (Mixed.classes s xs) Y := by
  obtain ⟨hx,hy,hf,hg,hp,hsup,he⟩ :=
    nilpotent_specialization.{0} s σ hs v u hu p q h hi hj hr ι hc a b ha hb hk ho
  refine ⟨hx,hy,hsup,fun xs hxs ↦ ?_⟩
  exact ⟨valid_on_support ι _ s u hc hf.2.1 hf.1 hxs,
    valid_on_support ι _ s u hc hg.2.1 hg.1 (hsup.ge.trans hxs),
    same_cycle ι _ s u hc _ hf.2.1 hg.2.1 hf.1 hg.1 hp he hxs⟩

end BMSZ.AC.Rees
