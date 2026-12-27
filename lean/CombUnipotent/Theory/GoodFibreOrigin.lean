import CombUnipotent.Theory.GoodFibreTerm

/-! # The initial cycle as a theorem of the actual family -/

noncomputable section

namespace BMSZ.Theory.GoodFibre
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
open GoodOrigin
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

attribute [local instance] GoodOrigin.tower

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)
  {ys : DualPart} (hc : HasColumns (0 : Module.End ℂ S.V) ys)

include hc in
theorem reduced : Reduced d hd ys := by
  intro X v h
  have hb : Below (0 : Module.End ℂ S.V) ys := fun n ↦ (hc n).le
  have hv := h.valid d hd hb
  have he : (good v (h.square hd) d).compact =
      lifted S.toClassicalGroup X.E ∘ FamilyBounds.compact d.standard.line := by
    funext k
    apply AddMonoidHom.ext
    intro z
    rw [Function.comp_apply,lift_scalar,compact_action v (h.square hd) d,h.compact d hd]
  rw [he] at hv ⊢
  have ha := Cycle.power_iff.mp (annihilation S.toClassicalGroup X.E hb)
  rw [pow_one] at ha
  rw [Cycle.Reduced.thin _ _ (algebraic S.toClassicalGroup X.E) hv ha]
  exact sum v hd hc

variable {xs : DualPart} {p : Paint xs}

include hd in
theorem computed (a : p.Realizes S) (e : S.cycles = lines d (SquareRoot.orbit p))
    {X : Smooth S} (u : InductionStep.Line X) (hu : u.Correct) :
    S.cycles.has X.π (originCycle S.sig.kind S.signs) := by
  rw [e]
  have q := GoodOrigin.columns a hd
  exact GoodOrigin.read u d hd (fun n ↦ (q n).le) (reduced d hd q) hu

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M)

theorem origin (t : Paint xs) (h : (b.stages.obj t).sig.dim ≤ 1)
    (tests : OrbitFrame (b.stages.obj t)) (reg : tests ∈ D.orbitFrames (b.stages.obj t)) :
    Nonempty (Catalog.Origin D (b.stages.obj t)) :=
  GoodOrigin.origin b t h (reduced (b.covers t) h (GoodOrigin.columns (b.stages.labels t) h)) tests reg

end BMSZ.Theory.GoodFibre
