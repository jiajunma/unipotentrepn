import CombUnipotent.Analysis.OpenCellCompactMetaplecticDeck

/-! # The real block matrix on a middle summand -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativeMiddle
variable {C C'} (p : NativeMiddle C C')

open ClassicalSpace OrthogonalSum

open ContinuousLinearMap

def operator (g : A.G) : D' →L[ℝ] D' :=
  let i := p.j.toContinuousLinearMap
  i.comp ((A₀ g).comp (adjoint i)) + (1 - i.comp (adjoint i))

theorem operator_j (g x) : p.operator g (p.j x) = p.j (A₀ g x) := by
  change p.j (A₀ g (adjoint p.j.toContinuousLinearMap (p.j x))) +
    (p.j x - p.j (adjoint p.j.toContinuousLinearMap (p.j x))) = _
  rw [Gram.left_inverse,sub_self,add_zero]

theorem operator_fixed (g v) (hv : ∀ x, ⟪v,p.j x⟫_ℝ = 0) : p.operator g v = v := by
  change p.j (A₀ g (adjoint p.j.toContinuousLinearMap v)) +
    (v - p.j (adjoint p.j.toContinuousLinearMap v)) = _
  rw [Gram.adjoint_zero _ hv,map_zero,map_zero,sub_zero,zero_add]

theorem acts_iff {g u} : p.Acts g u ↔ B₀ u = p.operator g := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x,y,hy,rfl⟩ := p.orthogonal v
    rw [map_add,map_add,h.action,h.split _ hy,p.operator_j,p.operator_fixed _ _ hy]
  · intro h
    exact ⟨fun x ↦ by rw [h,p.operator_j],fun v hv ↦ by rw [h,p.operator_fixed _ _ hv]⟩

def block : A.G →* (D' →L[ℝ] D') where
  toFun := p.operator
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x,y,hy,rfl⟩ := p.orthogonal v
    rw [map_add,p.operator_j,p.operator_fixed _ _ hy,map_one]
    rfl
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨x,y,hy,rfl⟩ := p.orthogonal v
    rw [mul_def,comp_apply,map_add (p.operator _),map_add (p.operator h),
      p.operator_j,p.operator_j,p.operator_fixed _ _ hy,p.operator_fixed h _ hy,
      map_add,p.operator_j,p.operator_fixed _ _ hy,map_mul]
    rfl

theorem block_cont : Continuous p.block := by
  change Continuous p.operator
  exact (continuous_const.clm_comp (C.cont.clm_comp continuous_const)).add continuous_const

theorem commute (g i v) : p.block g (C'.ops p.metric₂ i v) = C'.ops p.metric₂ i (p.block g v) := by
  refine C'.ops_comm _ _ (fun k x ↦ ?_) i v
  obtain ⟨y,z,hz,rfl⟩ := p.orthogonal x
  have h (u) : ⟪C'.basic k z,p.j u⟫_ℝ = 0 := by
    obtain ⟨w,rfl⟩ := (C.axis p.metric₁ k).surjective u
    change ⟪C'.basic k z,p.j (C.basic k w)⟫_ℝ = 0
    rw [← p.middle_op,C'.basic_metric p.metric₂,hz]
  change p.operator g _ = C'.basic _ (p.operator g _)
  rw [map_add,map_add,p.middle_op,p.operator_j,p.operator_fixed _ _ h,map_add,p.operator_j,
    p.operator_fixed _ _ hz,map_add,p.middle_op]
  exact congrArg (fun x ↦ p.j x + C'.basic k z) (C.commute p.metric₁ (k,false) g y)

end NativeMiddle
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
