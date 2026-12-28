import CombUnipotent.Theory.GoodIntegralOscillatorCWHowe
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryBilinear

/-! # Compact admissibility on the ambient family from scalar-source Howe closure -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}

open RootDensity
variable {A U S : ClassicalGroup} {l m n : ℕ}
  (d : ClassicalGroup.Diagram S A U R l m n) (p : d.Phases)

include d in
theorem matching : Fock.Matching R.sig S.sig := by
  have h := d.signature
  rcases h.kinds with ⟨hr,ha,_⟩ | ⟨hr,_⟩
  · have e : U.sig.kind = A.sig.kind := d.tgt.trans d.src.symm
    have hv := R.sig.valid
    have hv₁ := A.sig.valid
    have hv₂ := U.sig.valid
    have hn : R.sig.kind ≠ .B := by
      intro h'
      rw [h',Valid,h.left,h.right] at hv
      unfold ActualExtension.orth at ha
      rw [e] at hv₂
      rcases ha with ha|ha <;> rw [ha,Valid] at hv₁ hv₂ <;> omega
    unfold ActualExtension.orth at hr ha
    apply Fock.Matching.symm
    rw [d.src] at ha
    rw [Fock.Matching,hr.resolve_left hn]
    cases e' : S.sig.kind <;> simp [e',Kind.dual] at ha ⊢
  exact Fock.Matching.symm (.inl (hr.trans d.src))

def ambient : OscillatorChoice.Standard R S :=
  ⟨n,d.ambient,d.D₀,p.large,p.middle,p.ambient.normalized _ _ (matching d)⟩

def pairs (R : ClassicalGroup) : Set GoodCoinvariant.Pair :=
  {T | ∃ (A U S : ClassicalGroup) (l m n : ℕ)
      (d : ClassicalGroup.Diagram S A U R l m n) (p : d.Phases),
    OrdinaryPair.restricted (ambient d p) = T}

theorem rank_of_closure (h : ∀ P ∈ pairs R, P.Closed) : LiftMultiplicity R := by
  intro A U S l m n d p
  have e : (OrdinaryPair.restricted (ambient d p)).Closed :=
    h _ ⟨A,U,S,l,m,n,d,p,rfl⟩
  exact OrdinaryPair.finite (ambient d p) (OrdinaryPair.filtered _ e)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
