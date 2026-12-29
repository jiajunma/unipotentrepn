import CombUnipotent.LeviExtension.WittEntries
import CombUnipotent.LeviExtension.WittPunctured

/-! # Laurent polynomial recovery on the full compact cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

open Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit

/-- The two additional coordinates are the scalar and its reciprocal. -/
def inputs (x : End ℂ V) (c : ℂ) : Coordinate V ⊕ Bool → ℂ :=
  Sum.elim (fun i ↦ i x) (fun b ↦ if b then c else c⁻¹)

theorem power_formulas (m : ℕ) (l : Coordinate V) :
    ∃ p q : MvPolynomial (Coordinate V ⊕ Bool) ℂ, ∀ (x : End ℂ V) (c : ℂ),
      MvPolynomial.eval (inputs x c) p = l (splitPower c m x) ∧
      MvPolynomial.eval (inputs x c) q = l (x - c • splitPower c m x) := by
  let j : Coordinate V → Coordinate V ⊕ Bool := Sum.inl
  have hu : Scalar (fun z : Coordinate V ⊕ Bool → ℂ ↦ z (.inr false) ^ (m+1)) :=
    ⟨MvPolynomial.X (.inr false) ^ (m+1),fun z ↦ by rw [map_pow,MvPolynomial.eval_X]⟩
  have hx := matrixOf_expression j
  have hp := Expression.smul hu (power_expression hx (m+1))
  have hq := hx.sub (Expression.smul (Scalar.coord (.inr true)) hp)
  obtain ⟨p,ep⟩ := hp.profile l
  obtain ⟨q,eq⟩ := hq.profile l
  refine ⟨p,q,fun x c ↦ ?_⟩
  rw [ep,eq]
  dsimp only
  rw [matrixOf_at j (inputs x c) x (fun _ ↦ rfl)]
  exact ⟨rfl,rfl⟩

/-- The same two polynomials work for every point in the nilpotent
cone of the source, every nonzero scalar and every lift in the cover. -/
theorem recover_entries {G : Type} [Group G] (s : Cover G Q)
    {m : ℕ} (hm : Even m) (hn : finrank ℂ V ≤ m+1) (l : Coordinate V) :
    ∃ p q : MvPolynomial (Coordinate V ⊕ Bool) ℂ,
      ∀ (g : G) (c : ℂ), c ≠ 0 → ∀ y : End ℂ (middle Q E), IsNilpotent y →
        MvPolynomial.eval (inputs (total hE s g c y) c) p = l ((s.rep g).conj (grading hE)) ∧
        MvPolynomial.eval (inputs (total hE s g c y) c) q =
          l ((s.rep g).conj (middleLift hE y)) := by
  obtain ⟨p,q,h⟩ := power_formulas m l
  refine ⟨p,q,fun g c hc y hy ↦ ?_⟩
  have he := h (total hE s g c y) c
  rw [total_middle hE s g hc hm hn hy,total_grading hE s g hc hm hn hy] at he
  exact he

end BMSZ.Theory.LeviExtension.CompactBase
