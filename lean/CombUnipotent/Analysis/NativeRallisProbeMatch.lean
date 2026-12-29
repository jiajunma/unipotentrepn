import CombUnipotent.Analysis.NativeRallisBlockMatch
import CombUnipotent.Analysis.NativeRallisNonzero

/-! # Matching the right translates of a single test on two simple actions -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke


open MatrixFamily

variable {J : Type} [Finite J] (φ : J → tests R)

theorem match_list {π : Bool → Theory.Action R.G} (q : ∀ i, Admitted R (π i))
    (s : ∀ i, (π i).Simple) (h : trace (q false) = trace (q true))
    (j : J) (hn : trace (q false) (φ j) ≠ 0) :
    ∃ u : image (q false) φ ≃ₗ[ℂ] image (q true) φ,
      ∀ l x, u (compress (q false) φ l x) = compress (q true) φ l (u x) := by
  refine match_generators (family φ q)
    (fun i ↦ compress_cyclic (q i) φ (s i)) (family_mul φ q) ?_ (j,1) ?_
  · rintro ⟨k,g⟩
    simp only [family,compress_trace,h]
  simpa only [family,compress_one] using hn

theorem match_compressions (a : Admitted R A) (b : Admitted R B)
    (sa : A.Simple) (sb : B.Simple) (h : trace a = trace b)
    (j : J) (hn : trace a (φ j) ≠ 0) :
    ∃ u : image a φ ≃ₗ[ℂ] image b φ,
      ∀ l x, u (compress a φ l x) = compress b φ l (u x) := by
  let π : Bool → Theory.Action R.G := fun i ↦ if i then B else A
  let q : ∀ i, Admitted R (π i) := fun i ↦ by cases i; exact a; exact b
  have s (i) : (π i).Simple := by cases i; exact sa; exact sb
  exact match_list φ q s h j hn

theorem shared_probe (a : Admitted R A) (b : Admitted R B)
    (sa : A.Simple) (sb : B.Simple) (h : trace a = trace b) :
    ∃ φ : Unit → tests R, Nontrivial (image a φ) ∧
      ∃ u : image a φ ≃ₗ[ℂ] image b φ,
        ∀ l x, u (compress a φ l x) = compress b φ l (u x) := by
  obtain ⟨f,hf⟩ := not_forall.mp (mt LinearMap.ext (nonzero R a sa))
  let ψ : Unit → tests R := fun _ ↦ f
  refine ⟨ψ,?_,match_compressions ψ a b sa sb h () hf⟩
  by_contra hs
  have := not_nontrivial_iff_subsingleton.mp hs
  apply hf
  change trace a (ψ ()) = 0
  rw [← compress_one,show compress a ψ ((),1) = 0 by exact Subsingleton.elim _ _,map_zero]

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
