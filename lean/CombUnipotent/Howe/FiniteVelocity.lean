import CombUnipotent.Howe.FiniteMotion

/-!
# Agreement of the compact and infinitesimal actions

Test a rational coefficient on the real lifted one-parameter groups.
The matrix differential then identifies its derivative on every compact
complex direction, including for a representation of mixed central type.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis Analysis.Polar.Lie Analysis.RootDensity
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment Fock.Schrodinger Analysis.StarExact.Decay
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open Theory.GoodOscillator Theory.GoodIntegral.Generation
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)}
  (d : S.CoverData) (w : WeakAction (S := S) π)

open Cycle.Stabilizer.SquareRoot PolynomialImage
open ClassicalSpace.PolarOrbit.Infinitesimal

variable (h : SmoothModerate S π) {n : ℤ}
  {r : ClassicalLift.Points S →* Module.End ℂ (FinitePart S π)}
  (hs : ClassicalCover (cover S.space S.sig.kind n))
  (c : RealMatrix (cover S.space S.sig.kind n) (ClassicalLift.compactLift d.standard.line))
  (hr : Rational (cover S.space S.sig.kind n) r)
  (hk : ∀ k, r (ClassicalLift.compactLift d.standard.line k) = finiteCompact S π k)

include hs c hr hk

theorem finiteAction_test (x : FinitePart S π) (l : Module.Dual ℂ (FinitePart S π))
    {L : Coordinate S.V}
    (hl : ∀ (a : Module.End ℂ S.V) (p : ℂ → ClassicalLift.Points S),
      Curve (cover S.space S.sig.kind n) 0 a p →
      ContinuousAt (fun z ↦ (cover S.space S.sig.kind n).vacuum (p z)) 0 →
      HasDerivAt (fun z ↦ l (r (p z) x)) (L a) 0)
    (b : real S.space) (hb : S.space.theta b.val = b.val) :
    L b.val = l (finiteAction d w h (realInclusion S.space b) x) := by
  let a : S.space.k := ⟨b.val,S.space.mem_k.mpr ⟨b.prop.1,hb⟩⟩
  have e := compactMotion_direction d b hb
  have hz : ClassicalLift.compactLift d.standard.line (compactMotion d b hb 0) = 1 := by
    rw [e.zero,map_one]
  have hd := MatrixDifferential.real_test hs (hr.coefficient x l) hl a
    (p := fun t ↦ ClassicalLift.compactLift d.standard.line (compactMotion d b hb t))
    hz (c.vacuum.comp e.cont).continuousAt (compactMotion_entry d b hb n)
  simp only [hk] at hd
  exact hd.unique (compactMotion_velocity d w h b hb x l)

theorem finiteAction_compact (a : S.space.k)
    (p : ℂ → ClassicalLift.Points S) (hp : Curve (cover S.space S.sig.kind n) 0 a.val p)
    (hv : ContinuousAt (fun z ↦ (cover S.space S.sig.kind n).vacuum (p z)) 0)
    (x : FinitePart S π) (l : Module.Dual ℂ (FinitePart S π)) :
    HasDerivAt (fun z ↦ l (r (p z) x))
      (l (finiteAction d w h ⟨a.val,(S.space.mem_k.mp a.prop).1⟩ x)) 0 := by
  obtain ⟨L,hL⟩ := MatrixDifferential.coefficient hs (hr.coefficient x l)
  have e := finiteAction_test d w h hs c hr hk x l hL
  suffices L a.val = l (finiteAction d w h ⟨a.val,(S.space.mem_k.mp a.prop).1⟩ x) by
    rw [← this]
    exact hL _ _ hp hv
  obtain ⟨b,b',hb,hb',eq⟩ := compact_split a
  have eq' : a.val = b.val + Complex.I • b'.val := congrArg Subtype.val eq
  rw [eq,eq',map_add,map_smul,e b hb,e b' hb',map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]

end BMSZ.AC
