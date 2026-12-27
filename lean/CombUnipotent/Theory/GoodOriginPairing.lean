import CombUnipotent.Theory.GoodOriginSigns

/-! # From the reduced zero-fibre coefficient to the full cycle -/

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
  {xs : DualPart} (hx : Below (0 : Module.End ℂ S.V) xs)

include hd in
theorem root_square (g : GroupOf S.toClassicalGroup) :
    SquareRoot.root S.space S.sig.kind g * SquareRoot.root S.space S.sig.kind g = 1 := by
  have e := (SquareRoot.mem S.space S.sig.kind g.val.1 g.val.2).mp g.prop
  change (g.val.2 : ℂ) * g.val.2 = 1
  split at e
  next hm =>
    have hz := zero_dim hd (by simp [hm])
    have : Subsingleton S.V := Module.finrank_zero_iff.mp (S.dimension_eq.trans hz)
    have ho : g.val.1 = 1 := Subtype.ext (LinearEquiv.ext fun _ ↦ Subsingleton.elim _ _)
    rw [ho,map_one] at e
    rw [← pow_two,e]
  rw [e,one_mul]

def Reduced (xs : DualPart) : Prop :=
  ∀ {X : Smooth S} (v : InductionStep.Line X) (h : Base v),
    (((index S.toClassicalGroup xs).reduced (shared_normal _)).associated
      (shared_covers d)).value (good v (h.square hd) d).compact =
      generator (unsigned S)

include hd hx in
theorem read (r : Reduced d hd xs) (hc : u.Correct) :
    (lines d xs).has Y.π (originCycle S.sig.kind S.signs) := by
  apply of_unsigned u d _ hc
  intro X v h
  apply line_reading d xs X.strong (line_admits v)
  have hv := h.valid d hd hx
  have hp := tiny_pair (S.dimension_eq.trans_le hd) (index S.toClassicalGroup xs)
    (shared_normal _) (kind _) (shared_correction _) (shared_covers d) (root_square hd) hv
  rw [r v h] at hp
  exact ⟨MultiplicityFree.generator _,layers S.V X.E,good v (h.square hd) d,hv,hp⟩

end BMSZ.Theory.GoodOrigin
