import CombUnipotent.Howe.SignProjection
import CombUnipotent.Analysis.NativeTwistDirection

/-!
# The compact-finite coordinates of a sign twist

The same embedding works at the new exponent. On every real native
axis the character at a parameter equals its square at half the
parameter, so no additional Lie term appears.
-/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis Analysis.Polar.Lie Analysis.Symplectic Analysis.RootDensity
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Fock.Schrodinger Analysis.StarExact.Decay
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open Cycle.Stabilizer.SquareRoot PolynomialImage
open ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {m n : ℤ} {d : S.CoverData} {χ : UnitaryCharacter S.G}
  {M : HC (cover S.space S.sig.kind m) X} {N : HC (cover S.space S.sig.kind n) X}

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] {π : S.G →* (E →L[ℂ] E)}
  {j : X →ₗ[ℂ] E}

theorem Signed.realizes (h : Signed d χ M N) (hχ : ∀ g, χ.val g * χ.val g = 1)
    (hi : RealizesFinite d π M j) : RealizesFinite d (χ.twist π) N j := by
  refine ⟨hi.injective,hi.image.trans (χ.twist_finite S.native.K.subtype).symm,?_,?_⟩
  · intro k x
    rw [h.compact_apply,map_smul,hi.compact]
    rfl
  obtain ⟨D,hd⟩ := hi.derivative
  have he (i) (t : ℝ) : χ.val ((S.native.paths d.finite).line i t) = 1 :=
    sign_on_line χ hχ ((S.native.axes d.finite).axis i).add t
  refine ⟨⟨D.atLine,?_⟩,?_⟩
  · intro i x L
    change HasDerivAt (fun t ↦ L (χ.val ((S.native.paths d.finite).line i t) •
      π ((S.native.paths d.finite).line i t) x)) (L (D.atLine i x)) 0
    simp only [he,one_smul]
    exact D.deriv i x L
  intro u x
  rw [h.lie]
  exact hd u x

variable {R : HC (cover S.space S.sig.kind m) Y}
  (hs : ClassicalCover (cover S.space S.sig.kind m))
  (ht : ClassicalCover (cover S.space S.sig.kind n))
  (c : RealMatrix (cover S.space S.sig.kind m) (ClassicalLift.compactLift d.standard.line))
  (e : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))

include hs ht c e in
theorem transport_projection (χ : UnitaryCharacter S.G) (hχ : ∀ g, χ.val g * χ.val g = 1)
    (hl : R.FiniteLength) (hi : RealizesFinite d π M j) (f : Projection R M) :
    ∃ T : HC (cover S.space S.sig.kind n) Y, ∃ U : HC (cover S.space S.sig.kind n) X,
      Signed d χ R T ∧ Signed d χ M U ∧ T.FiniteLength ∧ U.FiniteLength ∧
      RealizesFinite d (χ.twist π) U j ∧ ∃ g : Projection T U, g.p = f.p := by
  obtain ⟨T,hT,_⟩ := transport_sign d χ R hs ht c e hχ
  obtain ⟨U,hU,_⟩ := transport_sign d χ M hs ht c e hχ
  exact ⟨T,U,hT,hU,hT.finite_length hs.sheets ht.sheets hl,
    hU.finite_length hs.sheets ht.sheets (f.length hl).2,
    hU.realizes hχ hi,hT.projection ht.sheets hU f,rfl⟩

end BMSZ.AC.HC
