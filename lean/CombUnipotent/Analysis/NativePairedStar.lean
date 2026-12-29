import CombUnipotent.Analysis.NativeReversedStar
import CombUnipotent.Analysis.NativeStarValues
import CombUnipotent.Analysis.NativeDualTensors
import CombUnipotent.Analysis.NativeRallisPaired

/-! # The dual representative and the reduced bilinear form in (7.7) -/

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

attribute [local instance] CompletedTensor.first_countable first_quotient polynormable_quotient
variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [PolynormableSpace ℂ V] [FirstCountableTopology V] [ContinuousConstSMul ℂ F]

theorem paired_star (h : Z.Matching X hX D)
    (e : PairedEquiv (Z.I.ambient D hX.first (laws X O j)).left
      (Z.I.ambient D hX.first (laws X O j)).right (Pairing.reduce (Z.I.target.form 1)) ρ σ K)
    (b : QuotientDual.Paired ρ σ K) (hj : j = j') (hi : ι = ι') (hc : ∀ g k, Commute (j' g) (ι' k))
    (I : MatrixIntegral dg (coefficients π J) (fun g ↦ coefficients ρ K (j' g)) p q c) :
    ∃ d : PairedEquiv ((target C).onQuotient Z.I.left) ((target C).onRight Z.I.left)
        (Pairing.reduce Z.I.left.form) ((b.starTarget j' ι' hc).onQuotient I)
        ((b.starTarget j' ι' hc).onRight I) (Pairing.reduce I.form),
      (∀ z, d.left (Z.I.left.form.ker.mkQ (Z.I.fromLeft z)) =
        I.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E) e.left.toContinuousLinearMap
          (Z.I.fromRight z))) ∧
      ∀ w, d.right (Z.I.left.form.flip.ker.mkQ (Z.I.fromLeftDual w)) =
        I.form.flip.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ V)
          e.right.toContinuousLinearMap (Z.I.fromRightDual w)) := by
  subst j' ι'
  obtain ⟨ψ,hψ,he⟩ := Z.reverse_star X hX D h e b rfl rfl hc I
  let T := b.starTarget j ι hc
  let v := Z.I.left.form.flip.ker.mkQL.comp Z.I.fromLeftDual
  let f := CompletedTensor.map (ContinuousLinearMap.id ℂ V) e.right.toContinuousLinearMap
  let w := I.form.flip.ker.mkQL.comp (f.comp Z.I.fromRightDual)
  obtain ⟨hl,sl⟩ := Z.I.open_left_dual
  obtain ⟨hr,sr⟩ := Z.I.open_right_dual
  obtain ⟨hf,sf⟩ := CompletedTensor.map_open_surjective (ContinuousLinearMap.id ℂ V)
    e.right.toContinuousLinearMap Function.surjective_id e.right.surjective
    (Homeomorph.refl _).isOpenMap e.right.isOpenMap
  have hv : Function.Surjective v := Z.I.left.form.flip.ker.mkQ_surjective.comp sl
  have ov : IsOpenMap v := Z.I.left.form.flip.ker.isOpenMap_mkQ.comp hl
  have hw : Function.Surjective w := I.form.flip.ker.mkQ_surjective.comp (sf.comp sr)
  have ow : IsOpenMap w := I.form.flip.ker.isOpenMap_mkQ.comp (hf.comp hr)
  have hm (x y) : Pairing.reduce I.form (ψ x) (w y) =
      Pairing.reduce Z.I.left.form x (v y) := by
    obtain ⟨x,rfl⟩ := Z.I.left.form.ker.mkQ_surjective x
    obtain ⟨z,rfl⟩ := Z.I.open_left.2 x
    rw [hψ]
    exact (e.star_value j Z.I.right (Z.reverse_coefficient X hX D) I _ _).trans
      ((h.2.1 z y).symm.trans (h.1 z y))
  obtain ⟨d,hd,hy⟩ := PairedEquiv.of_right_quotients (QuotientDual.paired (target C) Z.I.left)
    (QuotientDual.paired T I) ψ he v w hv ov hw ow hm
  exact ⟨d,hd.symm ▸ hψ,hy⟩

end BMSZ.Analysis.Symplectic.Two.Averages
