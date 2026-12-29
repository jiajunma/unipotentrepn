import CombUnipotent.Analysis.NativeJacobi
import CombUnipotent.Analysis.HeisenbergJacobiTransport
import CombUnipotent.Analysis.HeisenbergWeylInverse

/-!
# The smooth extension with its prescribed compact character, JAMS 6.2

The covering data on both sides are fixed first. We use the smooth
Stone–von Neumann theorem to extend the representation on its given
space, with uniqueness as a representation on that space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open Heisenberg Symplectic Symplectic.Two SemidirectProduct
attribute [local instance] Jacobi.topology

universe u
variable {S A : ClassicalGroup}

namespace SchrödingerPair
variable (P : SchrödingerPair S A)

def character (k : S.G × A.G) :=
  zeta P.target.standard.line P.source.standard.line k.1 k.2

theorem normalized_extension :
    Jacobi.Normalized (Heisenberg.schrodinger P.dim) (compactPair (S := S) (A := A)) P.character P.extended :=
  ⟨P.extended_restrict,fun k hk u h ↦ P.extended_vacuum k hk u ((vacuum_iff u).mp h)⟩

theorem extension_eq (σ : Point P.dim ⋊[P.motion] (S.G × A.G) →*
    (Model P.dim ≃L[ℂ] Model P.dim))
    (h : Jacobi.Normalized (Heisenberg.schrodinger P.dim) (compactPair (S := S) (A := A)) P.character σ) :
    σ = P.extended :=
  P.vacuum_unique_extension.unique
    ⟨h.restrict,fun k hk u hu ↦ h.vacuum k hk u ((vacuum_iff u).mpr hu)⟩
    ⟨P.extended_restrict,P.extended_vacuum⟩

/-- Normalized smooth extension for arbitrary spaces, using the whole
vacuum line and the fixed action on the normal Heisenberg group. -/
def SmoothExtension :=
  ∀ {F : Type u} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
    [T2Space F] [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]
    (π : Point P.dim →* (F ≃L[ℂ] F)), InCategory π →
      ∃! σ : Point P.dim ⋊[P.motion] (S.G × A.G) →* (F ≃L[ℂ] F),
        Jacobi.Normalized π (compactPair (S := S) (A := A)) P.character σ ∧ Jacobi.SmoothAction σ

theorem smooth_extension : SmoothExtension.{u} P := by
  intro F _ _ _ _ _ _ _ _ π hπ
  obtain ⟨T,hT⟩ := stone_von_neumann _ π hπ
  exact Jacobi.unique_transport (π := Heisenberg.schrodinger P.dim) T hT
    P.extended_smooth P.normalized_extension P.extension_eq

end SchrödingerPair

/-- The extension is obtained for the prescribed covers and characters,
including disconnected groups and the zero-dimensional case. -/
theorem lemma_6_2 (s : S.CoverData) (a : A.CoverData) (hd : A.sig.kind = S.sig.kind.dual) :
    ∃ P : SchrödingerPair S A, P.target = s ∧ P.source = a ∧
      SchrödingerPair.SmoothExtension.{u} P := by
  obtain ⟨l,B,⟨D⟩,h⟩ := s.oscillator a (Or.inl hd)
  let P : SchrödingerPair S A := ⟨s,a,hd,l,B,D,h⟩
  exact ⟨P,rfl,rfl,P.smooth_extension⟩

theorem standard_smooth_extension (s a : RootDensity.Signature) (hd : a.kind = s.kind.dual) :
    SchrödingerPair.SmoothExtension.{u} (standardPair s a hd) :=
  (standardPair s a hd).smooth_extension

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
