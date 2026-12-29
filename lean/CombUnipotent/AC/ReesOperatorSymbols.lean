import CombUnipotent.AC.ReesSliceAlgebra
import CombUnipotent.AC.ReesCartanSplit
import CombUnipotent.AC.ReesGeneratedImage
import CombUnipotent.AC.ReesCommutingResidues

/-! # Generation of a residue algebra by the full compact cover and slice symbols
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine MvPolynomial
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A R : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ)
    (v : G →* Aˣ) (u : G →* Rˣ) (hu : ∀ g, σ (v g) = (u g : R))
    (a b : A) (D : Q.g →ₗ[ℂ] A)

include hs hu in
theorem symbols_generate {B : Type} [CommRing B] [Algebra ℂ B]
    (ι : B →ₐ[ℂ] R) (ha : σ a = 0) (hb : σ b = 0)
    (hg : Algebra.adjoin ℂ
      (({a,b} : Set A) ∪ Set.range D ∪ Set.range fun g : G ↦ (v g : A)) = ⊤)
    (hd : ∀ x, σ (D x) ∈ Set.range ι) :
    Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : R)) = ⊤ := by
  refine generate_image σ hs _ _ hg ?_
  rintro z ((hz | ⟨x,rfl⟩) | ⟨g,rfl⟩)
  · have hz' : σ z = 0 := by
      rcases hz with rfl | h
      · exact ha
      · exact (congrArg σ (show z = b from h)).trans hb
    rw [hz']
    exact Subalgebra.zero_mem _
  · exact Algebra.subset_adjoin (Or.inl (hd x))
  · exact Algebra.subset_adjoin (Or.inr ⟨g,(hu g).symm⟩)

variable [FiniteDimensional ℂ V]

include hs hu in
/-- The homogenized bracket, compact covariance and vanishing compact
symbols suffice. No presentation of the annihilator ideal is needed. -/
theorem operator_symbols
    (ha : σ a = 0) (hb : σ b = 0)
    (hl : ∀ x y, D x * D y - D y * D x = a * D (bracket x y))
    (he : ∀ g (x : Q.g),
      D ⟨(s.rep g).conj x.val,Q.conj_mem_g (s.compact g).1 x.prop⟩ * (v g : A) =
        (v g : A) * D x)
    (hk : ∀ c : Q.k, σ (D ⟨c.val,(Q.mem_k.mp c.prop).1⟩) = 0)
    (hg : Algebra.adjoin ℂ
      (({a,b} : Set A) ∪ Set.range D ∪ Set.range fun g : G ↦ (v g : A)) = ⊤) :
    ∃ ι : Affine.RingOf Q →ₐ[ℂ] R,
      (∀ l, ι (Affine.coordinate Q l) = σ (D (HC.direction Q l))) ∧
      (∀ g r, ι (Affine.action s g r) = (u g : R) * ι r * (↑(u g)⁻¹ : R)) ∧
      Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : R)) = ⊤ := by
  let D₀ := σ.toLinearMap.comp D
  have hc : ∀ x y, Commute (D₀ x) (D₀ y) :=
    commuting_residues σ a ha D (fun x y ↦ ⟨_,hl x y⟩)
  obtain ⟨ι,hι⟩ := slice_algebra D₀ hc
  refine ⟨ι,hι,slice_equivariant D₀ s u ?_ ι hι,
    symbols_generate σ hs v u hu a b D ι ha hb hg ?_⟩
  · intro g x
    have e := congrArg σ (he g x)
    rw [map_mul,map_mul,hu] at e
    exact e
  · intro x
    obtain ⟨l,e⟩ := eliminate_compact D₀ hk x
    exact ⟨Affine.coordinate Q l,(hι l).trans e.symm⟩

end BMSZ.AC.Rees
