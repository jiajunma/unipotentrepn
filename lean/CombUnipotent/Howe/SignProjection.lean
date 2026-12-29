import CombUnipotent.Howe.TransportSign
import CombUnipotent.AC.ExactProjection

/-!
# Invariant submodules and surjections through a sign twist

On the real compact lifts the scalar multiplier is invertible. Use
rationality separately at the two exponents to recover stability and
equivariance under the whole complex compact group.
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

namespace Signed

variable (h : Signed d χ M N)
  (hs : Sheet (cover S.space S.sig.kind m)) (ht : Sheet (cover S.space S.sig.kind n))

include h

theorem compact_apply (k : S.native.K) (x : X) :
    N.K (ClassicalLift.compactLift d.standard.line k) x =
      χ.val k.val • M.K (ClassicalLift.compactLift d.standard.line k) x := by
  rw [h.compact,signedCompact_apply]

include hs ht in
theorem invariant (L : Submodule ℂ X) : N.Invariant L ↔ M.Invariant L := by
  change (N.Stable L ∧ ∀ a x, x ∈ L → N.D a x ∈ L) ↔
    (M.Stable L ∧ ∀ a x, x ∈ L → M.D a x ∈ L)
  rw [h.lie]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro hn
    apply M.reg.stable hs
    intro z x hx
    obtain ⟨k,hk⟩ := lift_onto d m z
    have hy := L.smul_mem (χ.val k.val⁻¹) (hn (ClassicalLift.compactLift d.standard.line k) x hx)
    rwa [h.compact_apply,← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul,hk] at hy
  intro hm
  apply N.reg.stable ht
  intro z x hx
  obtain ⟨k,hk⟩ := lift_onto d n z
  rw [← hk,h.compact_apply]
  exact L.smul_mem _ (hm _ _ hx)

include hs ht in
theorem finite_length (hl : M.FiniteLength) : N.FiniteLength := by
  let i : N.Parts → M.Parts := fun U ↦ ⟨U.val,(h.invariant hs ht _).mp U.prop⟩
  have hi : StrictMono i := fun _ _ he ↦ he
  exact ⟨Subrelation.wf (fun {U V} (he : U > V) ↦ hi he) (InvImage.wf i hl.acc),
    Subrelation.wf (fun {U V} (he : U < V) ↦ hi he) (InvImage.wf i hl.dcc)⟩

variable {R : HC (cover S.space S.sig.kind m) Y} {T : HC (cover S.space S.sig.kind n) Y}
  (k : Signed d χ R T)

include ht k

theorem respects {f : X →ₗ[ℂ] Y} (hf : Respects M R f) : Respects N T f := by
  constructor
  · apply N.reg.intertwines T.reg ht
    intro z x
    obtain ⟨a,ha⟩ := lift_onto d n z
    rw [← ha,h.compact_apply,k.compact_apply,map_smul,hf.compact]
  intro a x
  rw [h.lie,k.lie,hf.lie]

def projection (f : Projection M R) : Projection N T :=
  ⟨f.p,h.respects ht k f.respects,f.onto⟩

theorem projection_map (f : Projection M R) : (h.projection ht k f).p = f.p := rfl

end Signed

end BMSZ.AC.HC
