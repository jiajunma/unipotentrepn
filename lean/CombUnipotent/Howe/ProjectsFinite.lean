import CombUnipotent.Howe.RowCover
import CombUnipotent.Howe.FiniteProjection
import CombUnipotent.AC.HCIrreducible

/-!
# Projections onto a prescribed compact-finite part

Keep the linear map to the ambient representation. A change of sign or
of vacuum exponent leaves this map unchanged. Passage to a continuous
quotient composes it with the prescribed arrow.
-/

noncomputable section
namespace BMSZ.AC.HC
open Analysis Analysis.Symplectic Analysis.RootDensity
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment PolynomialImage
open Cycle.Stabilizer.SquareRoot

variable {S : ClassicalGroup} {E F X Y : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {m n : ℤ} {d : S.CoverData}
  {M : HC (cover S.space S.sig.kind m) X}
  {N : HC (cover S.space S.sig.kind m) Y}
  {π : S.G →* (E →L[ℂ] E)} {j : X →ₗ[ℂ] E}

def ProjectsFinite (d : S.CoverData) (π : S.G →* (E →L[ℂ] E))
    (M : HC (cover S.space S.sig.kind m) X) (j : X →ₗ[ℂ] E) : Prop :=
  ∃ T : HC (cover S.space S.sig.kind m) (FinitePart S π),
    RealizesFinite d π T (FinitePart S π).subtype ∧
    ∃ p : Projection M T, ∀ x, (p.p x).val = j x

namespace ProjectsFinite

theorem of_coordinates (hs : ClassicalCover (cover S.space S.sig.kind m))
    (hi : RealizesFinite d π M j) (hl : M.FiniteLength) : ProjectsFinite d π M j := by
  obtain ⟨D,hD⟩ := hi.derivative
  obtain ⟨T,_,ht,f,hf,ho,he⟩ := finite_image d hs hi.image hi.compact D hD hl
  exact ⟨T,ht,⟨f,hf,ho⟩,he⟩

theorem precomp (h : ProjectsFinite d π M j) (q : Projection N M) :
    ProjectsFinite d π N (j.comp q.p) := by
  obtain ⟨T,ht,p,hp⟩ := h
  exact ⟨T,ht,⟨p.p.comp q.p,p.respects.comp q.respects,p.onto.comp q.onto⟩,fun x ↦ hp (q.p x)⟩

theorem signed [ContinuousSMul ℂ E] (h : ProjectsFinite d π M j)
    (hl : M.FiniteLength) {χ : UnitaryCharacter S.G} (hχ : ∀ g, χ.val g * χ.val g = 1)
    (hs : ClassicalCover (cover S.space S.sig.kind m))
    (ht : ClassicalCover (cover S.space S.sig.kind n))
    (c : RealMatrix (cover S.space S.sig.kind m) (ClassicalLift.compactLift d.standard.line))
    (e : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
    {R : HC (cover S.space S.sig.kind n) X} (k : Signed d χ M R) :
    ProjectsFinite d (χ.twist π) R j := by
  obtain ⟨T,ht',p,hp⟩ := h
  obtain ⟨U,hu,_⟩ := transport_sign d χ T hs ht c e hχ
  have a := of_coordinates ht (hu.realizes hχ ht')
    (hu.finite_length hs.sheets ht.sheets (p.length hl).2)
  have b := a.precomp (k.projection ht.sheets hu p)
  have he : (FinitePart S π).subtype.comp (k.projection ht.sheets hu p).p = j :=
    LinearMap.ext hp
  rwa [he] at b

theorem continuous (h : ProjectsFinite d π M j) (hl : M.FiniteLength)
    (hs : ClassicalCover (cover S.space S.sig.kind m))
    {ρ : S.G →* (F →L[ℂ] F)} (u : SmoothModerate S π) (v : CasselmanWallach d ρ)
    (f : E →L[ℂ] F) (ho : Function.Surjective f) (he : ∀ g x, f (π g x) = ρ g (f x)) :
    ProjectsFinite d ρ M (f.toLinearMap.comp j) := by
  obtain ⟨T,ht,p,hp⟩ := h
  obtain ⟨R,_,hr,q,⟨hq,hq',heq⟩,_⟩ :=
    finite_projection ht u v f ho he hs (p.length hl).2
  refine ⟨R,hr,⟨q.comp p.p,hq.comp p.respects,hq'.comp p.onto⟩,fun x ↦ ?_⟩
  exact (heq (p.p x)).trans (congrArg f (hp x))

end ProjectsFinite

end BMSZ.AC.HC
