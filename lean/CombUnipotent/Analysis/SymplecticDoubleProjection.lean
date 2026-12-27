import CombUnipotent.Analysis.SymplecticGeneralLift
import CombUnipotent.Analysis.SymplecticFubini

/-! # Both full-lift projections from the two successive averages -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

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

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem Averages.first_projection [MeasurableMul G] [dg.IsMulRightInvariant] :
    Projects B (Z.I.source.step 1) π :=
  project_input B (π := π) (J := J) _

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem Averages.coefficient (h : H) (x : Z.I.source.Left 1) (v : Z.I.source.Right 1) :
    Z.I.source.reduced (Move.const (coefficients π J) 1) B.move h x v =
      Pairing.reduce (Z.I.source.form 1) ((target B).onQuotient (Z.I.source.step 1) h x) v := by
  obtain ⟨x,rfl⟩ := (Z.I.source.form 1).ker.mkQ_surjective x
  obtain ⟨y,rfl⟩ := (Z.I.source.form 1).flip.ker.mkQ_surjective v
  exact Z.I.source.translate_left (Move.const (coefficients π J) 1) B.move h x y

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem Averages.second_projection [MeasurableMul H] [dh.IsMulRightInvariant] :
    Projects C Z.I.left ((target B).onQuotient (Z.I.source.step 1)) := by
  apply project
  intro g k x u
  rw [Z.coefficient,Z.coefficient,map_mul]
  rfl

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem Averages.first_bound (N : Formula T r dg) (h : Margins S T U μ)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    {α : Type*} (d : RadialPolynomial.Geometry t α) :
    Bounded d S.kind.mult (corrected S T μ) Ξ
      ((target B).onQuotient (Z.I.source.step 1)) (Pairing.reduce (Z.I.source.form 1)) := by
  obtain ⟨X'⟩ := Z.input N h ht
  obtain ⟨p,_⟩ := Z.I.source_bound X' hs N.cartan Z.cont.measurable t h.initial Z.source Z.first
  exact (quotient_bound_iff (target B) (Z.I.source.step 1) d hs.pos).mpr ⟨p⟩

omit [PolynormableSpace ℂ E] [FirstCountableTopology E] in
theorem Averages.first_test (N : Formula T r dg) (h : Margins S T U μ)
    (hs : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ)
    (ht : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ')
    {α : Type*} (d : RadialPolynomial.Geometry t α) {ε : ℝ}
    (h₁ : ε < second S T U) (h₂ : S.kind.delta + ε < ActualMargins.first S T μ + second S T U) :
    Convergent d S.kind.mult (S.kind.nu S.dim + ε) U.dim Ξ
      ((target B).onQuotient (Z.I.source.step 1)) (Pairing.reduce (Z.I.source.form 1)) :=
  next_convergent (Z.first_bound N h hs ht d) h₁ h₂

end Two
end BMSZ.Analysis.Symplectic
