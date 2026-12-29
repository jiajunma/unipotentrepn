import CombUnipotent.LeviExtension.EffectiveFamily
import CombUnipotent.LeviExtension.EffectiveCone
import CombUnipotent.LeviExtension.WittSeparation
import CombUnipotent.LeviExtension.WittTrace
import CombUnipotent.Analysis.IntegralPolarCover

/-! # The punctured Witt symbol with its full coefficient action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open Orbit Orbit.Isotropic ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment BMSZ.AC
variable {V G S : Type} [AddCommGroup V] [Module ℂ V] [Group G] [CommRing S] [Algebra ℂ S]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {E : Submodule ℂ V}
  (hE : Isotropic Q E) (s : Cover G Q)

def wittSymbol (φ : Poly (middle Q E) →ₐ[ℂ] S) (c : S) (g : G) :=
  symbol (middleLift hE) (grading hE) (fun k ↦ (s.rep k).conjAlgEquiv ℂ) c (matrixAt φ) g

theorem witt_entry (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (h : ∀ p, (∀ x : End ℂ (middle Q E), ev x p = 0) → φ p = 0)
    (c : S) (l : Coordinate V) (g : G) :
    read l (wittSymbol hE s φ c g) =
      c * algebraMap ℂ S (l ((s.rep g).conj (grading hE))) +
      φ (MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE))) := by
  have he (v : S ⊗[ℂ] End ℂ V) :
      act S ((s.rep g).conjAlgEquiv ℂ) v = (s.rep g).conj.toLinearMap.lTensor S v := by
    induction v with
    | tmul => rfl
    | add _ _ hx hy => rw [map_add,hx,hy,map_add]
  rw [wittSymbol,symbol,map_add,act_smul,act_pure,he,map_add,read_smul,read_pure,
    ← Algebra.algebraMap_eq_smul_one,read_map,read_map,matrixAt_entry φ h]
  rfl

theorem witt_recovery {N : Type} [AddCommGroup N] [Module ℂ N]
    [Module (Poly (middle Q E)) N] [IsScalarTower ℂ (Poly (middle Q E)) N]
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    {T : Subalgebra ℂ (G → S)} {c d : S} (hc : d*c = 1) (hd : (fun _ : G ↦ d) ∈ T)
    (ht : inside T (wittSymbol hE s φ c)) :
    inside T (fun g ↦ (1 : S) ⊗ₜ[ℂ] (s.rep g).conj (grading hE)) := by
  obtain ⟨n,_,hp⟩ := uniform_power (S := S) hs hn
  exact base_in_symbol (middleLift hE) (grading hE) (fun g ↦ (s.rep g).conjAlgEquiv ℂ)
    (middle_mul hE) (grading_cubic hE) (grading_mul_middle hE) (middle_mul_grading hE)
    hc hd ⟨n,hp φ hφ⟩ ht

end BMSZ.Theory.LeviExtension.Effective
