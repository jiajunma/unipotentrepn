import CombUnipotent.Theory.GoodOscillatorWeakCategory

/-! # The ordinary CW chart evaluated using its direction labels -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential
open Analysis.OpenCell.Compact InducedUnitary

theorem regular {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B] {D : Directions S.G B}
    {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    {π : S.G →* (E →L[ℂ] E)} {d : B →ₐ[ℂ] Module.End ℂ E}
    (h : InductionStep.Compatible D π d) (hs : ∀ x, Continuous fun g ↦ π g x)
    (r : D.generators) (hr : Direction (D.curve r)) (x : E) (L : E →L[ℂ] ℂ) (n : ℕ) :
    ContDiff ℝ n (fun t ↦ L (π (D.curve r t) x)) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact L.continuous.comp ((hs x).comp hr.cont)
  | succ n ih =>
    have he (t : ℝ) : HasDerivAt (fun s ↦ L (π (D.curve r s) x))
        (L (π (D.curve r t) (d r x))) t := by
      have hh (g : S.G) : HasDerivAt (fun s ↦ L (π (g * D.curve r s) x))
          (L (π g (d r x))) 0 := by
        simp only [map_mul]
        exact h r x (L.comp (π g))
      simpa only [one_mul] using Extension.Direction.full (f := fun g ↦ L (π g x))
        (g := fun g ↦ L (π g (d r x))) hr hh 1 t
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (he t).differentiableAt,by simp,?_⟩
    rw [show deriv (fun t ↦ L (π (D.curve r t) x)) = _ from funext fun t ↦ (he t).deriv]
    exact ih _

variable {D : LocalData} {M : Models} {s : Kind} {z : Signs} {f : RealForm D M s z}

theorem AtGroup.covers (a : AtGroup f) {d : ℝ → f.base.G} (hd : Direction d) :
    ∃ r : f.dirs.generators, f.dirs.curve r = d := by
  obtain ⟨X,hX,_⟩ := GoodDirections.existsUnique_axis f.cover d hd
  rw [a.directions]
  let j := mapped f.cover a.iso
  exact ⟨⟨j.i X,X,rfl⟩,(GoodDirections.Generators.curve _ _ _).trans hX⟩

theorem category_iff (u : AtGroup f) : WeakCategory f ↔ f.Smoothness := by
  refine ⟨fun h ↦ h.category u,fun h ↦ ⟨h.poly,h.count,h.complete,h.strong,?_,h.lines,h.twists⟩⟩
  intro X hX d hd x L
  obtain ⟨r,rfl⟩ := u.covers hd
  obtain ⟨δ,hδ⟩ := h.derived X hX
  simpa only [Nat.cast_ofNat] using! regular (S := f.base) hδ (h.strong X hX) r hd x L 2

theorem conditions_iff {b : Catalog D M} (u : LieModels b) : Conditions b ↔ Groups b := by
  refine ⟨fun h ↦ h.groups u,fun h ↦ ⟨?_,h.pairs,h.nonzero,h.constants⟩⟩
  exact fun s z k ↦ (category_iff (u s z k).toAtGroup).mpr (h.smooth s z k)

end BMSZ.Theory.GoodOscillator
