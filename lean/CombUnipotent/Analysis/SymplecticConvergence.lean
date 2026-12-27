import CombUnipotent.Analysis.SymplecticAmbient

/-! # All four strict convergence tests of the corrected Proposition 7.4 -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K K' K₀ : Type*} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K₀]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Two

attribute [local instance] model_poly CompletedTensor.polynormable

variable (Z : Averages dh dg π J B C S T U t r μ Ξ')

open Heisenberg.TensorIdentification

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

variable (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem Averages.four
    (h : Margins S T U μ) (a : ActualExtension.Ambient T U R)
    (M : Formula S t dh) (N : Formula T r dg)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    (hc : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) Ξ₀)
    {α β γ : Type*} (d : RadialPolynomial.Geometry t α) (d' : RadialPolynomial.Geometry r β)
    (d₀ : RadialPolynomial.Geometry s γ) :
    Convergent d' S.kind.mult (T.kind.nu T.dim) S.dim Ξ' π J ∧
    Convergent d S.kind.mult (S.kind.nu S.dim) U.dim Ξ
      ((target B).onQuotient (Z.I.source.step 1)) (Pairing.reduce (Z.I.source.form 1)) ∧
    Convergent d S.kind.mult (S.kind.nu S.dim) (T.dim + (U.dim : ℝ)) Ξ
      (fun _ ↦ ContinuousLinearMap.id ℂ ℂ) (LinearMap.mul ℂ ℂ) ∧
    ConvergentPair d' d₀ S.kind.mult U.dim Ξ' Ξ₀ π J
      (Z.I.ambient D hsplit.first (laws X O j)).left (Pairing.reduce (Z.I.target.form 1)) := by
  obtain ⟨Z'⟩ := ambient_HC h a hc
  obtain ⟨X'⟩ := Z.input N h ht
  let : UniformSpace (Z.I.source.Right 1) := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace (Z.I.target.Right 1) := IsTopologicalAddGroup.rightUniformSpace _
  exact Iterations.four_convergences_of_duals
    (a := (π : G → E →L[ℂ] E)) (b := J)
    (b₁ := Pairing.reduce (Z.I.source.form 1)) (b₂ := Pairing.reduce (Z.I.target.form 1))
    X' (S.restrictedDensity M.subset M.pos)
    hs Z' M.cartan N.cartan Z.cont.measurable h.initial h.middle h.joint Z.I D hsplit.first
    (move X O j) (laws X O j) B.move_laws d d' d₀ (fun _ _ _ ↦ rfl)
    ⟨ContinuousLinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩
    ⟨ContinuousLinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩

end Two
end BMSZ.Analysis.Symplectic
