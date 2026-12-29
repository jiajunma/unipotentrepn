import CombUnipotent.Howe.SignVelocity
import CombUnipotent.Howe.SheetCovariance
import CombUnipotent.Howe.ExponentLaw

/-!
# Transport between the two compact normalizations in consecutive rows

Neither the larger algebraic input nor its twist needs a globalization.
The Lie algebra action stays fixed on the original vector space.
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
  {m n : ℤ} (d : S.CoverData) (χ : UnitaryCharacter S.G)
  (M : HC (cover S.space S.sig.kind m) X)
  (hs : ClassicalCover (cover S.space S.sig.kind m))
  (ht : ClassicalCover (cover S.space S.sig.kind n))
  (c : RealMatrix (cover S.space S.sig.kind m) (ClassicalLift.compactLift d.standard.line))
  (e : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
  (hχ : ∀ g, χ.val g * χ.val g = 1)

variable {r : ClassicalLift.Points S →* Module.End ℂ X}
  (hr : Rational (cover S.space S.sig.kind n) r)
  (hk : ∀ k, r (ClassicalLift.compactLift d.standard.line k) = signedCompact d χ M k)

include ht hr hk in
theorem signedCompact_cov (g : ClassicalLift.Points S) (a : S.space.g) (x : X) :
    r g (M.D a x) = M.D (compactAd (cover S.space S.sig.kind n) g a) (r g x) := by
  refine hr.covariance ht.sheets M.D ?_ g a x
  intro z B y
  obtain ⟨k,hk'⟩ := lift_onto d n z
  rw [← hk',hk,signedCompact_apply,signedCompact_apply,map_smul,M.cov]
  rfl

/-- The prescribed compact action and Lie action on the same vector space. -/
structure Signed (N : HC (cover S.space S.sig.kind n) X) : Prop where
  lie : N.D = M.D
  compact : ∀ k, N.K (ClassicalLift.compactLift d.standard.line k) = signedCompact d χ M k

include hs ht c e hχ in
theorem transport_sign :
    ∃! N : HC (cover S.space S.sig.kind n) X, Signed d χ M N := by
  obtain ⟨q,⟨hq,hq'⟩,hu⟩ := signedCompact_extension d χ M ht c e
  let N : HC (cover S.space S.sig.kind n) X := {
    K := q
    D := M.D
    lie := M.lie
    cov := signedCompact_cov d χ M ht hq hq'
    reg := hq
    diff := by
      intro a
      obtain ⟨p,hp,hv⟩ := compact_curve ht a
      exact ⟨p,hp.origin,hv,curve_entry hp,
        signedCompact_derivative d χ M hs ht c e hχ hq hq' a p hp hv⟩ }
  refine ⟨N,⟨rfl,hq'⟩,?_⟩
  intro T h
  have ext {A B : HC (cover S.space S.sig.kind n) X}
      (eq : A.K = B.K) (ed : A.D = B.D) : A = B := by
    cases A
    cases B
    cases eq
    cases ed
    rfl
  exact ext (hu T.K ⟨T.reg,h.compact⟩) h.lie

include hs ht c e in
theorem change_exponent :
    ∃! N : HC (cover S.space S.sig.kind n) X, N.K = M.K ∧ N.D = M.D := by
  obtain ⟨N,hN,hu⟩ := transport_sign d (UnitaryCharacter.trivial S.G) M hs ht c e
    (fun _ ↦ one_mul (1 : ℂ))
  have eq (k : S.native.K) :
      signedCompact d (UnitaryCharacter.trivial S.G) M k =
        M.K (ClassicalLift.compactLift d.standard.line k) := by
    apply LinearMap.ext
    intro x
    exact one_smul ℂ _
  have hk : N.K = M.K :=
    rational_unique ht.sheets (lift_onto d n) N.reg (M.reg.change_exponent hs ht)
      (fun k ↦ (hN.compact k).trans (eq k))
  refine ⟨N,⟨hk,hN.lie⟩,?_⟩
  intro T hT
  exact hu T ⟨hT.2,fun k ↦ by rw [hT.1,eq]⟩

end BMSZ.AC.HC
