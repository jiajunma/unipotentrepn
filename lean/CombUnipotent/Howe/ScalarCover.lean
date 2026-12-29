import CombUnipotent.Analysis.NativeRallisFull
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryRegistered

/-!
# The matrix source for all appearing Rallis problems

Compare the specified normalized oscillator with a pullback along
the covering projection. The second vacuum exponent vanishes because
the target is split. No extension diagram, embedding of a subgroup
or choice of painting is required.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open Analysis Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.RootDensity

variable {S R : ClassicalGroup} (W : Standard R S)
  (P : SchrödingerPair R S.linearPart)

theorem Appearing.matrix_source (h : Appearing S.sig R.sig) :
    S.linearPart.sig.kind = R.sig.kind.dual := by
  change Positive.source S.sig.kind = _
  rw [h.kind]
  cases e : S.sig.kind <;> simp [Positive.source, Kind.dual]

namespace OrdinaryPair

def over_cover : Oscillator (R.G × S.G) P.dim where
  atPoint x := P.ω.atPoint (x.1,S.native.cover.proj x.2)
  one v := by
    rw [Prod.snd_one,map_one]
    exact P.ω.one v
  mul x y v := by
    rw [Prod.snd_mul,map_mul]
    exact P.ω.mul (x.1,S.native.cover.proj x.2) (y.1,S.native.cover.proj y.2) v
  strong v := (P.ω.strong v).comp (continuous_fst.prodMk (S.native.cover.cont.comp continuous_snd))

def over_pair : DualPair R.native.defining S.native.defining (over_cover P) where
  howe := P.model.howe
  basis := P.model.basis
  implements x := P.model.implements (x.1,S.native.cover.proj x.2)

theorem split_exponent (h : Appearing S.sig R.sig) (k : Kind) :
    exponent k (imbalance R.sig) = 0 := by
  have e : imbalance R.sig = 0 := sub_eq_zero.mpr (congrArg Nat.cast h.split.symm)
  cases k <;> simp [exponent,e]

theorem over_normalized (s : S.CoverData) (h : Appearing S.sig R.sig) :
    Normalized (over_cover P) P.target.standard.line s.standard.line := by
  intro x hx g hg
  have he : S.native.cover.proj g ∈ Kernel.compact S.linearPart.native.defining.data.rep := hg
  have e := P.normalized x hx _ he
  have a : imbalance S.linearPart.sig = imbalance S.sig := rfl
  simp only [over_cover,zeta,split_exponent h,a,zpow_zero,mul_one] at e ⊢
  exact e

/-- The isomorphism transports every operator, including the action
of the kernel of the covering map. -/
theorem matrix_comparison (h : Appearing S.sig R.sig) :
    ∃ (P : SchrödingerPair R S.linearPart) (e : Model P.dim ≃L[ℂ] Model W.l),
      ∀ g k x, e ((P.ω.atPoint (g,S.native.cover.proj k)).op x) = (W.Ω.atPoint (g,k)).op (e x) := by
  obtain ⟨n,ω,⟨u⟩,hu⟩ := W.cover.oscillator S.linear_cover (.inl h.matrix_source)
  let P : SchrödingerPair R S.linearPart :=
    ⟨W.cover,S.linear_cover,h.matrix_source,n,ω,u,hu⟩
  let Q : Standard R S :=
    ⟨n,over_cover P,over_pair P,W.cover,W.source,over_normalized P W.source h⟩
  obtain ⟨e,_,he⟩ := Q.equivalent W h.matching
  exact ⟨P,e,fun g k ↦ he (g,k)⟩

end OrdinaryPair
end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
