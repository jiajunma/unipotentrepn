import CombUnipotent.Analysis.NativeStarIso
import CombUnipotent.Analysis.SymplecticTransfer

/-! # The star quotient in any paired model of the reverse inner integral -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two.Averages
open MeasureTheory Heisenberg Heisenberg.TensorIdentification RootDensity QuotientDual

attribute [local instance] Two.model_poly CompletedTensor.polynormable
variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace L] {dg : Measure G} {dh : Measure H}
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
  {E V W F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V} {μ : ℝ} {Ξ : Coord T.rank → ℝ}
  {j j' : G →* L} {ι ι' : Y →* L}
  (Z : Two.Averages dh dg π J B C S T U t r μ Ξ)
  (X : Product l m ≃L[ℂ] Model n) (hX : Splits X O B C j ι)
  (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t))
  {ρ : L →* (W →L[ℂ] W)} {σ : L →* (F →L[ℂ] F)} {K : Pairing W F}
  {p : Seminorm ℂ (CompletedTensor E W)} {q : Seminorm ℂ (CompletedTensor V F)} {c : ℝ}

theorem reverse_star (h : Z.Matching X hX D)
    (e : PairedEquiv (Z.I.ambient D hX.first (laws X O j)).left
      (Z.I.ambient D hX.first (laws X O j)).right (Pairing.reduce (Z.I.target.form 1)) ρ σ K)
    (b : QuotientDual.Paired ρ σ K) (hj : j = j') (hi : ι = ι') (hc : ∀ g k, Commute (j' g) (ι' k))
    (I : MatrixIntegral dg (coefficients π J) (fun g ↦ coefficients ρ K (j' g)) p q c) :
    ∃ ψ : Z.I.LeftLift ≃L[ℂ] (_ ⧸ I.form.ker),
      (∀ z, ψ (Z.I.left.form.ker.mkQ (Z.I.fromLeft z)) =
        I.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E) e.left.toContinuousLinearMap
          (Z.I.fromRight z))) ∧
      ∀ k x, ψ ((target C).onQuotient Z.I.left k x) = (b.starTarget j' ι' hc).onQuotient I k (ψ x) := by
  subst j' ι'
  obtain ⟨φ,hz,_,hφ⟩ := h.2.2
  exact e.star_iso_on b j ι hc Z.I.right (Z.reverse_coefficient X hX D) I
    ((target C).onQuotient Z.I.left) φ (fun z ↦ Z.I.left.form.ker.mkQ (Z.I.fromLeft z))
    Z.I.fromRight hz hφ

end BMSZ.Analysis.Symplectic.Two.Averages
