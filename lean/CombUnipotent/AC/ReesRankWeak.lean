import CombUnipotent.Analysis.IntegralGoodWeak
import CombUnipotent.AC.ReesRankDimension

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {xs : DualPart}
    {J : Type} [Fintype J] (M : J → Type)
    [∀ j, AddCommGroup (M j)] [∀ j, Module (Poly V) (M j)]
    [∀ j, Module ℂ (M j)] [∀ j, IsScalarTower ℂ (Poly V) (M j)]
    [∀ j, IsNoetherian (Poly V) (M j)]
    (O : OrbitRanks V xs)

/-- The weak sums at any common cutoff are additive on finite products. -/
theorem weak_product (n : ℕ) :
    O.weak (∀ j, M j) n = ∑ j, O.weak (M j) n := by
  classical
  have hsingle : ∀ i ∈ O.points,
      Finsupp.single i
          ((∑ k ∈ Finset.range n,
            finrank ℂ (Fibre (Layer (∀ j, M j) O.ideal k) (O.matrix i))) : ℤ) =
        ∑ j, Finsupp.single i
          ((∑ k ∈ Finset.range n,
            finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i))) : ℤ) := by
    intro i hi
    have hcoeff :
        (∑ k ∈ Finset.range n,
          (finrank ℂ (Fibre (Layer (∀ j, M j) O.ideal k) (O.matrix i)) : ℤ)) =
        ∑ k ∈ Finset.range n, ∑ j,
          (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [layer_product_rank M O.ideal (O.matrix i) (O.vanish i hi) k,
        Nat.cast_sum]
    calc
      Finsupp.single i
          ((∑ k ∈ Finset.range n,
            finrank ℂ (Fibre (Layer (∀ j, M j) O.ideal k) (O.matrix i))) : ℤ) =
        Finsupp.single i (∑ k ∈ Finset.range n, ∑ j,
          (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ)) :=
            congrArg (fun c ↦ Finsupp.single i c) hcoeff
      _ = ∑ k ∈ Finset.range n, Finsupp.single i (∑ j,
          (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ)) :=
            map_sum (Finsupp.singleAddHom i)
              (fun k ↦ ∑ j,
                (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ))
              (Finset.range n)
      _ = ∑ k ∈ Finset.range n, ∑ j, Finsupp.single i
          (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ) := by
            apply Finset.sum_congr rfl
            intro k _
            exact map_sum (Finsupp.singleAddHom i)
              (fun j ↦
                (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ))
              Finset.univ
      _ = ∑ j, ∑ k ∈ Finset.range n, Finsupp.single i
          (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ) :=
            Finset.sum_comm
      _ = ∑ j, Finsupp.single i
          (∑ k ∈ Finset.range n,
            (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ)) := by
            apply Finset.sum_congr rfl
            intro j _
            exact (map_sum (Finsupp.singleAddHom i)
              (fun k ↦
                (finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i)) : ℤ))
              (Finset.range n)).symm
  calc
    O.weak (∀ j, M j) n =
        ∑ i ∈ O.points, Finsupp.single i
          ((∑ k ∈ Finset.range n,
            finrank ℂ (Fibre (Layer (∀ j, M j) O.ideal k) (O.matrix i))) : ℤ) := rfl
    _ = ∑ i ∈ O.points, ∑ j, Finsupp.single i
          ((∑ k ∈ Finset.range n,
            finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i))) : ℤ) :=
        Finset.sum_congr rfl hsingle
    _ = ∑ j, ∑ i ∈ O.points, Finsupp.single i
          ((∑ k ∈ Finset.range n,
            finrank ℂ (Fibre (Layer (M j) O.ideal k) (O.matrix i))) : ℤ) :=
        Finset.sum_comm
    _ = ∑ j, O.weak (M j) n := by
        apply Finset.sum_congr rfl
        intro j _
        rfl

end BMSZ.AC.Rees
