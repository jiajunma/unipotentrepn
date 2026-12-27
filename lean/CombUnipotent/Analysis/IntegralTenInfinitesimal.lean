import CombUnipotent.Analysis.IntegralTenCenter
import CombUnipotent.Analysis.IntegralTenScalar

/-! # Lemma 10.7 on the actual smooth full lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open Symplectic Heisenberg Heisenberg.TensorIdentification CompletedTensor
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} {Ω : Oscillator (G × H) l} {π : H →* (E →L[ℂ] E)}
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {R R' : Type*} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R']
  {D : Directions G R} {D' : Directions H R'} {d : R →ₐ[ℂ] Module.End ℂ (LiftSpace Ω π)}
  {e : R' →ₐ[ℂ] Module.End ℂ E} {w : R →ₐ[ℂ] Module.End ℂ (Model l)}
  {w' : R' →ₐ[ℂ] Module.End ℂ (Model l)}
open RootDensity
variable {Z Z' : Type*} {s a : Signature} {C : Center s Z R} {C' : Center a Z' R'}
  {S : Antipode D'} {x : ℕ} {xs : DualPart}
  [PolynormableSpace ℂ E] [FirstCountableTopology E]

/-- This uses only the oscillator and spectral statements of Przebinda.
The character on the entire smooth lift follows without knowing that
the lift is irreducible or even nonzero. -/
theorem lemma_10_7 (h : Neutral.Delete s a x xs)
    (T : Przebinda C C' w w') (ht : C'.Transpose S)
    (hd : Compatible D (full Ω π) d) (he : Compatible D' π e)
    (hw : Compatible D (Symplectic.target Ω).act w) (hw' : Compatible D' (rightAction Ω) w')
    (hi : ∀ r u, D'.curve r (-u) = (D'.curve r u)⁻¹)
    (hc : Infinitesimal e C'.incl (C'.character xs)) :
    Infinitesimal d C.incl (C.character (x :: xs)) := by
  intro z v
  have hop : w (C.incl z) = w' (S.op (C'.incl (T.transfer z))) := by
    rw [ht.fixed,T.image h.rank]
  exact scalar_full hd he hw hw' S hi _ _ hop _ (fun y ↦ by
    rw [hc,T.character h]) v

/-- Both choices of sign in (3.16), including the trivial character. -/
theorem lemma_10_7_twisted {β : UnitaryCharacter H} (h : Neutral.Delete s a x xs)
    (T : Przebinda C C' w w') (ht : C'.Transpose S)
    {d' : R →ₐ[ℂ] Module.End ℂ (LiftSpace Ω (β.twist π))}
    (hd : Compatible D (full Ω (β.twist π)) d') (he : Compatible D' π e)
    (hw : Compatible D (Symplectic.target Ω).act w) (hw' : Compatible D' (rightAction Ω) w')
    (hi : ∀ r u, D'.curve r (-u) = (D'.curve r u)⁻¹)
    (ha : ∀ r u v, D'.curve r (u + v) = D'.curve r u * D'.curve r v)
    (hb : ∀ g, β.val g * β.val g = 1) (hc : Infinitesimal e C'.incl (C'.character xs)) :
    Infinitesimal d' C.incl (C.character (x :: xs)) :=
  lemma_10_7 h T ht hd (he.twist β hb ha) hw hw' hi hc

end InductionStep

end BMSZ.Analysis.SectionTen
