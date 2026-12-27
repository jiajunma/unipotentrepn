import CombUnipotent.Analysis.OpenCellCompactTenNative

/-! # Genuineness at the common central element in Theorem 7.5 -/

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
open OpenCell Induction Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)
variable {s : Kind} {xs : DualPart} {q : Signs}
  {S₀ : Type*} [Group S₀] {η : S₀ →* U.G} {m₀ : A.G →* U.G}
  {Z I V : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup V] [Module ℂ V]
  {Q : Gram.Parabolic m₀ η U.native.K.subtype} {Y : Gram.Witt Q A₀ B₀ Z}
  (W : Diagonal.Forms Y T I) (M : Hyperbolic.Space W.b)
  (hj : ∀ x, ∃ y, M.R (Y.j x) = Y.j y) (E : (W.planeDatum M hj).Paper V)
  {P : Subgroup R.G}
namespace Family
variable (F : Family A U R s xs q) (k : Cases s xs)
  (D₀ : Diagonal Y P T F.j F.ι)

variable {E₀ : Type*} [AddCommGroup E₀] [Module ℂ E₀] [UniformSpace E₀]
  [IsUniformAddGroup E₀] (π : A.G →* (E₀ →L[ℂ] E₀)) (ψ : P →* ℂ)

include k D₀ C in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] [FiniteDimensional ℝ Z] in
theorem overlap (hπ : InductionStep.Genuine A.native.defining π)
    (hψ : s = .B → ∀ t : P, T t = 1 → t ≠ 1 → ψ t = -1) :
    Diagonal.Forms.Genuine D₀ ψ π := by
  intro g hg x
  by_cases he : g = 1
  · subst g
    rw [show (⟨F.j 1,overlap_mem D₀ 1 hg⟩ : P) = 1 from Subtype.ext (map_one _),map_one,
      map_one,one_smul]
    rfl
  have hs : A.sig.kind = .M := by
    by_contra hh
    exact he (C.faithful (F.phase k).source hh (hg.trans (map_one A₀).symm))
  have hs' : s = .B := by
    rw [(F.d k).src,F.kind] at hs
    cases e : s <;> simp [Kind.dual,e] at hs ⊢
  have hn : F.j g ≠ 1 := by
    rw [← F.left k]
    exact fun h ↦ he (((F.d k).genuine hs).1 (h.trans (map_one _).symm))
  have ht : T (F.j g) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [D₀.left,hg]
    rfl
  rw [hπ hs g ((C.kernel g).mp hg) he,hψ hs' _ ht (fun h ↦ hn (congrArg Subtype.val h)),
    neg_one_smul,neg_neg]

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
