import CombUnipotent.Analysis.NativeRadial
import CombUnipotent.Analysis.IntegralFockDoublePair

/-!
# The joint bound and weak containment on the same oscillator

Fix the vacuum characters when constructing the action. The source restriction
on the dense Schwartz space extends to its actual unitary action on L².
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory RootDensity Heisenberg Symplectic Symplectic.Two

/-- A normalized dual pair of the two prescribed real groups. -/
structure SchrödingerPair (S A : ClassicalGroup) where
  target : S.CoverData
  source : A.CoverData
  dual : A.sig.kind = S.sig.kind.dual
  dim : ℕ
  ω : Oscillator (S.G × A.G) dim
  model : DualPair S.native.defining A.native.defining ω
  normalized : Normalized ω target.standard.line source.standard.line

variable {S A : ClassicalGroup}

/-- The groups and their vacuum lines are fixed before the representation
or either vector of a matrix coefficient is supplied. -/
theorem schrodinger_exists (s : S.CoverData) (a : A.CoverData)
    (hd : A.sig.kind = S.sig.kind.dual) : Nonempty (SchrödingerPair S A) := by
  obtain ⟨l, B, ⟨D⟩, h⟩ := s.oscillator a (Or.inl hd)
  exact ⟨⟨s, a, hd, l, B, D, h⟩⟩

def standardPair (s a : Signature) (hd : a.kind = s.kind.dual) :
    SchrödingerPair (standardGroup s) (standardGroup a) :=
  Classical.choice (schrodinger_exists (standardGroup_cover s) (standardGroup_cover a)
    (by simpa using hd))

theorem uniform_iff_compact (S : ClassicalGroup) :
    Oscillator.Uniform S.native.coord ↔ CompactSpace S.G :=
  Oscillator.uniform_iff
    ((S.native.native.continuous_mass S.sig S.native.matched.fits).comp S.native.cover.cont)
    (fun b ↦ S.native.cover.proper.isCompact_preimage
      (S.native.native.compact_mass S.sig S.native.matched.fits b))

/-- The exponential in the correction, with all cross terms retained. -/
def jointRate (S A : ClassicalGroup) (g : S.G × A.G) : ℝ :=
  Real.exp (joint S.sig.kind.alpha S.sig.kind.beta S.sig.dim A.sig.dim
    (S.native.coord g.1) (A.native.coord g.2))

namespace SchrödingerPair
variable (P : SchrödingerPair S A)

include P in
theorem rate_eq (g : S.G × A.G) :
    Oscillator.rate S.sig.copies S.sig.zeroWeights A.sig.zeroWeights
      (S.native.coord g.1) (A.native.coord g.2) = jointRate S A g := by
  have h := dual_copies P.dual
  rw [Oscillator.rate, weights_dim S.sig, h, weights_dim A.sig, ← h, S.sig.copies_eq]
  rfl

/-- Corrected Lemma 6.8 with the lower bound at the fixed vacuum. -/
theorem lemma_6_8 :
    ∃ p q : Seminorm ℂ (Model P.dim), Continuous p ∧ Continuous q ∧
      CoeffBound P.ω.coeff p q (jointRate S A) ∧
      ∀ g, jointRate S A g ≤ ‖P.ω.vacuum g‖ := by
  simpa only [P.rate_eq] using P.model.estimate P.dual

/-- Sharpness against an arbitrary majorant on the two groups. -/
theorem majorant_iff (b : S.G × A.G → ℝ) :
    (∃ p q : Seminorm ℂ (Model P.dim), Continuous p ∧ Continuous q ∧
      CoeffBound P.ω.coeff p q b) ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ g, jointRate S A g ≤ C * b g := by
  simpa only [Function.comp_apply, P.rate_eq] using
    Oscillator.bound_iff (P.model.frames P.dual) b

/-- The original product of powers of the two defining eigenvalue functions. -/
theorem separated_iff :
    (∃ p q : Seminorm ℂ (Model P.dim), Continuous p ∧ Continuous q ∧
      CoeffBound P.ω.coeff p q
        (fun g ↦ S.polarPsi g.1 ^ A.sig.dim * A.polarPsi g.2 ^ S.sig.dim)) ↔
      CompactSpace S.G ∨ CompactSpace A.G := by
  rw [← uniform_iff_compact, ← uniform_iff_compact A, ← P.model.separated_iff P.dual]
  have h := dual_copies P.dual
  simp only [Oscillator.separated, weights_dim S.sig]
  simp only [h, weights_dim A.sig, A.sig.copies_eq,
    polarPsi, P.dual, Kind.dual_mult]

/-- Lemma 6.13 on the completion of this very Schwartz representation.
The split plane uses its length function, even when the partner is zero. -/
theorem lemma_6_13 (dg : Measure A.G) [dg.IsHaarMeasure]
    (hn : A.sig.kind.nu A.sig.dim ≤ S.sig.dim) :
    Positive.WeakRegular dg P.ω.second.hilbert.act := by
  have := A.native.localG
  let T := A.native.haar dg
  let Z := lastChart P.dual (P.model.frames P.dual) S.native.origin
  have hτ := P.ω.second.hilbert.strong
  refine ActualExtension.lemma_6_13 T.cartan (A.sig.restrictedDensity T.subset T.pos) hn
    (Positive.CHH.weak dg hτ) (fun e ↦ (A.native.plane dg).weak hτ e.2.1 e.2.2.1 e.2.2.2)
    (LinearMap.range wave) wave_dense Z.op Z.cont ?_ ?_
  · intro y
    exact Positive.measurable_coeff hτ y y
  · intro y
    let u := smoothWave.symm y
    refine ⟨Z.u u, Z.v (bar u), fun g ↦ ?_⟩
    have he := P.ω.second.wave_coeff u u g
    rw [show wave u = y.val from smoothWave_inv y] at he
    rw [he]
    exact Z.model g u (bar u)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
