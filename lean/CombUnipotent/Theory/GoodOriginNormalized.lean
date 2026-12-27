import CombUnipotent.Theory.GoodOriginModule

/-! # The normalizing character on initial lines -/

noncomputable section

namespace BMSZ.Theory.GoodOrigin
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD

variable {S : Stage} {Y : Smooth S} (u : InductionStep.Line Y)
  (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)

/-- Start with the genuine character in type M and the trivial
line on every linear group. The negative odd line is a twist. -/
structure Base : Prop where
  genuine : S.sig.kind = .M → ∀ g, S.native.defining.data.rep g = 1 → g ≠ 1 →
    u.character.val g = -1
  ordinary : S.sig.kind ≠ .M → ∀ g, u.character.val g = 1

include hd in
theorem zero_dim (hb : S.sig.kind ≠ .B) : S.sig.dim = 0 := by
  have e := (valid_iff (p := S.signs) (s := S.sig.kind)).mp S.sig.valid |>.2
  change S.sig.dim % 2 = _ at e
  rw [ite_eq_right hb] at e
  omega

include hd in
theorem odd_dim (hb : S.sig.kind = .B) : S.sig.dim = 1 := by
  have e := (valid_iff (p := S.signs) (s := S.sig.kind)).mp S.sig.valid |>.2
  change S.sig.dim % 2 = _ at e
  rw [ite_eq_left hb] at e
  omega

namespace Base
variable {u} (h : Base u)
include hd h

theorem square (g : S.G) : u.character.val g * u.character.val g = 1 := by
  by_cases hm : S.sig.kind = .M
  · by_cases e : g = 1
    · rw [e,map_one,one_mul]
    · rw [h.genuine hm g (GoodParameter.matrix (zero_dim hd (by simp [hm])) g) e]
      simp
  rw [h.ordinary hm,one_mul]

theorem compact (k : S.native.K) :
    u.character.val k = SquareRoot.root S.space S.sig.kind
      (FamilyBounds.compact d.standard.line k) := by
  change u.character.val k = if S.sig.kind = .M then d.standard.line.value k else 1
  split
  next hm =>
    have e := zero_dim hd (by simp [hm])
    by_cases he : k.val = 1
    · rw [he,map_one,d.standard.line.one]
    rw [h.genuine hm _ (GoodParameter.matrix e k) he]
    exact (GoodParameter.sign d e hm k he).symm
  next hm => exact h.ordinary hm _

theorem valid {xs : DualPart} (hx : Below (0 : Module.End ℂ S.V) xs) :
    Cycle.Valid (shared S.toClassicalGroup) (FamilyBounds.compact d.standard.line)
      xs (good u (h.square hd) d).compact := by
  have := tower S.V Y.E
  have := Module.Finite.of_surjective u.coord.symm.toLinearEquiv.toLinearMap
    u.coord.symm.surjective
  refine Cycle.valid_iff.mpr ⟨noetherian _ _,⟨1,annihilation _ _ hx⟩,
    lifted S.toClassicalGroup Y.E,?_,compatible _ _,algebraic _ _⟩
  funext k
  apply AddMonoidHom.ext
  intro z
  rw [Function.comp_apply,lift_scalar,compact_action u (h.square hd) d,h.compact d hd]

end Base

end BMSZ.Theory.GoodOrigin
