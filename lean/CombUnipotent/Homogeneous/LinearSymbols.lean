import CombUnipotent.Homogeneous.SymbolAlgebra

/-! # Finite generators for redundant linear coordinates -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical TensorProduct

variable {K X Y Z : Type*} [Field K]
variable {A : CoordAlg K X} {χ : A →ₐ[K] K}
  {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {v u : X → V} {a b : V}
variable {ι : Type*} {r : X → Module.Dual K V ⊕ ι → K}

/-- All the linear functionals can be retained as convenient
coordinates without affecting finite generation. -/
theorem symbols_vector (h : ∀ x l, r x (.inl l) = l (v x)) :
    PolynomialVector (symbols r) v := by
  intro l
  simpa only [h] using symbol_mem r (.inl l)

theorem linear_symbols_finite [FiniteDimensional K V] [Finite ι]
    (h : ∀ x l, r x (.inl l) = l (v x)) :
    Algebra.FiniteType K (symbols r) := by
  let e := Module.finBasis K V
  let s : X → Fin (Module.finrank K V) ⊕ ι → K :=
    fun x ↦ Sum.elim (e.equivFun (v x)) (fun i ↦ r x (.inr i))
  have hv : PolynomialVector (symbols s) v :=
    PolynomialVector.coordinate e (fun j ↦ symbol_mem s (.inl j))
  have he : symbols r = symbols s := by
    apply le_antisymm
    · apply symbols_le
      rintro (l|i)
      · simp only [h]; exact hv _
      · exact symbol_mem s (.inr i)
    · apply symbols_le
      rintro (j|i)
      · exact symbols_vector h ((LinearMap.proj j).comp e.equivFun.toLinearMap)
      · exact symbol_mem r (.inr i)
  rw [he]
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

/-- The coordinate algebra of the image of a polynomial vector in a
finite-dimensional ambient vector space. -/
def linearSymbols (v : X → V) : CoordAlg K X :=
  symbols (fun x (l : Module.Dual K V) ↦ l (v x))

theorem polynomial_linearSymbols (v : X → V) : PolynomialVector (linearSymbols (K := K) v) v :=
  fun l ↦ symbol_mem _ l

theorem linearSymbols_finite [FiniteDimensional K V] (v : X → V) :
    Algebra.FiniteType K (linearSymbols (K := K) v) := by
  let e := Module.finBasis K V
  let s := fun x ↦ e.equivFun (v x)
  have he : linearSymbols (K := K) v = symbols s := by
    apply le_antisymm
    · apply symbols_le
      exact PolynomialVector.coordinate e (fun j ↦ symbol_mem s j)
    · apply symbols_le
      exact fun j ↦ polynomial_linearSymbols (K := K) v ((LinearMap.proj j).comp e.equivFun.toLinearMap)
  rw [he]
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

end BMSZ.Homogeneous
