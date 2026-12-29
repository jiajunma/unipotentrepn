import CombUnipotent.AC.SliceBasis

/-! # Removing the compact summand of a symbol
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open BMSZ.AC.Affine MvPolynomial
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V}

theorem eliminate_compact {R : Type} [Ring R] [Algebra ℂ R]
    (D : Q.g →ₗ[ℂ] R)
    (hk : ∀ c : Q.k, D ⟨c.val,(Q.mem_k.mp c.prop).1⟩ = 0) :
  ∀ a : Q.g, ∃ l, D a = D (HC.direction Q l) := by
  intro a
  let c : Q.k := ⟨_, Q.compactPart_mem a.prop⟩
  let p : Q.p := ⟨_, Q.noncompactPart_mem a.prop⟩
  obtain ⟨l, hl⟩ := HC.direction_onto Q p
  refine ⟨l, ?_⟩
  have h : (⟨c.val, (Q.mem_k.mp c.prop).1⟩ : Q.g) + HC.direction Q l = a := by
    rw [hl]
    exact Subtype.ext (Q.cartan_sum _)
  rw [← h, map_add, hk c, zero_add]

end BMSZ.AC.Rees
