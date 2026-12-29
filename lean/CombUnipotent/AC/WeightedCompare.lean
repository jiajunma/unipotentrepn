import CombUnipotent.AC.WeightedSymbols
import CombUnipotent.AC.SymbolProject

/-! # Agreement with the comparison of Lemma 8.4 -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial BMSZ.AC.Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

open Filtered Filtered.Natural
variable {M : HC s X} (F : HC.Filtration M)
  (hv : Cycle.Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (hs : ClassicalCover s)

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

namespace Model

abbrev weightedMap :=
  (Z.presentation M F.agrees).comparison Z.onto Z.src Z.tgt Z.actions F.good

theorem compare_pure {j m : ℕ} (p : Slot ι j) (x : F.levels.space m) :
    Z.weightedMap F (Z.projectRaw F (p.val ⊗ₜ[ℂ] F.levels.term m x)) =
      Z.rawSymbol F (p.val ⊗ₜ[ℂ] F.levels.term m x) := by
  rw [Z.projectRaw_tmul,Z.rawSymbol_pure]
  exact (Z.presentation M F.agrees).formula Z.onto Z.src Z.tgt Z.actions F.good p x

theorem compare_tmul :
    ∀ p z, Z.weightedMap F (Z.projectRaw F (p ⊗ₜ[ℂ] z)) = Z.rawSymbol F (p ⊗ₜ[ℂ] z) := by
  apply Fock.by_terms
  · simp only [TensorProduct.zero_tmul,Z.projectRaw_zero,map_zero,implies_true]
  · intro p q z hp hq
    rw [TensorProduct.add_tmul,Z.projectRaw_add,map_add,hp,hq,map_add]
  · simp only [TensorProduct.tmul_zero,Z.projectRaw_zero,map_zero,implies_true]
  · intro p x y hx hy
    rw [TensorProduct.tmul_add,Z.projectRaw_add,map_add,hx,hy,map_add]
  exact fun _ p _ x ↦ Z.compare_pure F p x

theorem compare_raw (u : Pol ι ⊗[ℂ] F.levels.Gr) :
    Z.weightedMap F (Z.projectRaw F u) = Z.rawSymbol F u := by
  induction u using TensorProduct.inductionOn with
  | tmul p z => exact Z.compare_tmul F p z
  | add _ _ h k => rw [Z.projectRaw_add,map_add,h,k,map_add]

end Model

end BMSZ.AC
