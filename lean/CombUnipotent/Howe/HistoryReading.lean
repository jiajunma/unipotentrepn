import CombUnipotent.Howe.FiniteKernel
import CombUnipotent.Howe.HistoryRestriction
import CombUnipotent.Howe.ProjectionEstimate

/-!
# The two analytic readings in the full algebraic history

Fix the module on the first receiver before choosing the integral
history. Its own cycle and that of every integral module are computed in
arbitrary good filtrations. The second kernel has the difference of
the two markings, read on its actual compact-finite submodule.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.RootDensity Analysis.Positive.ClassicalRoots
open Theory.GoodTower Construction RowCharacters Orbit _root_.ILS
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open BMSZ.AC
open Analysis.StarExact
open scoped BMSZ.Cayley.KS.Fibres

variable {S : ClassicalGroup} {X Y : Action S.G} {d : S.CoverData}
  {xs : DualPart} {u : MarkedCycle}

theorem marked_restriction {T : HC (rowCover S) (rowPart X)}
    (ht : RealizesFinite d (operators X) T (rowPart X).subtype) (hl : T.FiniteLength)
    (hx : CasselmanWallach d (operators X)) (hy : CasselmanWallach d (operators Y))
    (hu : (FamilyBounds.lines d xs).has (operators X) u)
    (f : X.V →L[ℂ] Y.V) (he : X.Intertwines Y f) (ho : Function.Surjective f) (hp : IsOpenMap f) :
    ∃ R : HC (rowCover S) (rowPart Y), R.FiniteLength ∧
      RealizesFinite d (operators Y) R (rowPart Y).subtype ∧
    ∃ b : HC.Projection T R, (HC.sub b.respects.ker).FiniteLength ∧
      (∀ z, (b.p z).val = f z.val) ∧ (∀ z, z ∈ b.p.ker ↔ z.val ∈ f.ker) ∧
    ∃ v : MarkedCycle, v ≤ u ∧ (FamilyBounds.lines d xs).has (operators Y) v ∧
      (FamilyBounds.lines d xs).has
        (restricted (operators X) f.ker (kernel_stable (t := operators X) (r := operators Y)
          (q := f) he)) (u-v) ∧
      (∀ U : HC.Filtration R, U.Marks xs v) ∧
      ∀ K : HC.Filtration (HC.sub b.respects.ker), K.Marks xs (u-v) ∧
        ((Mixed.classes (rowCover S) xs).value K.good.graded = 0 ↔ u = v) := by
  obtain ⟨R,hr,hj,b,hk,hb,hb',_⟩ :=
    BMSZ.Howe.SmoothTower.restriction (X := X) (Y := Y) ht hl hx hy f he ho
  let C := FamilyBounds.lines d xs
  obtain ⟨w,v,hw,hv,e⟩ := C.exact (r := operators Y) hu f hp ho he
  have eq : u-v = w := by rw [e,add_sub_cancel_right]
  have hv' : v ≤ u := e.symm ▸ le_add_of_nonneg_left (C.effective hw)
  refine ⟨R,hr,hj,b,hk,hb,hb',v,hv',hv,eq.symm ▸ hw,hj.marked_cycle hy hv,?_⟩
  intro K
  obtain ⟨F⟩ := HC.filtration_nonempty hl
  obtain ⟨U⟩ := HC.filtration_nonempty hr
  have ha := ht.marked_cycle hx hu F
  have hc := hj.marked_cycle hy hv U
  exact ⟨eq.symm ▸ b.marked_kernel ha hc hw e K,(b.kernel_cycle ha hc K).2.2⟩

variable (P : Choices) {p : Paint xs} {A : AlgebraicRow (groupAt p.kind p.sign)}

theorem history_reading (h : AlgebraicHistory p A) :
    A.M.FiniteLength ∧
    ∃ (T : HC (rowCover (groupAt p.kind p.sign)) (rowPart (row_rep P p)))
      (a : HC.Projection A.M T) (u : MarkedCycle),
      T.FiniteLength ∧ RealizesFinite (cover p.kind p.sign) (operators (row_rep P p)) T
        (rowPart (row_rep P p)).subtype ∧
      (HC.sub a.respects.ker).FiniteLength ∧
      (paintCycles p).has (operators (row_rep P p)) u ∧ u ≤ p.cycle ∧
      (∀ F : HC.Filtration T, F.Marks (SquareRoot.orbit p) u) ∧
    ∀ i, Iterates p i →
      (row_rep P p).Quotient (repAt p i) ∧
      ∀ f : (row_rep P p).V →L[ℂ] (repAt p i).V,
        (row_rep P p).Intertwines (repAt p i) f → Function.Surjective f → IsOpenMap f →
      ∃ R : HC (rowCover (groupAt p.kind p.sign)) (rowPart (repAt p i)),
        R.FiniteLength ∧ RealizesFinite (cover p.kind p.sign) (operators (repAt p i)) R
          (rowPart (repAt p i)).subtype ∧
      ∃ b : HC.Projection T R, (HC.sub b.respects.ker).FiniteLength ∧
        (∀ z, (b.p z).val = f z.val) ∧
        (∀ z, z ∈ b.p.ker ↔ z.val ∈ f.ker) ∧
      ∃ v : MarkedCycle, v ≤ u ∧ (paintCycles p).has (operators (repAt p i)) v ∧
        (∀ U : HC.Filtration R, U.Marks (SquareRoot.orbit p) v) ∧
        ∀ K : HC.Filtration (HC.sub b.respects.ker), K.Marks (SquareRoot.orbit p) (u-v) ∧
          ((Mixed.classes (rowCover (groupAt p.kind p.sign)) (SquareRoot.orbit p)).value
            K.good.graded = 0 ↔ u = v) := by
  obtain ⟨hl,_,T,hT,ht,a,ha,_,_,_⟩ := h.projections P
  obtain ⟨u,hu,hle⟩ := full_upper P p
  refine ⟨hl,T,a,u,hT,ht,ha,hu,hle,ht.marked_cycle (row_smooth P p) hu,?_⟩
  intro i hi
  refine ⟨hi.quotient P,?_⟩
  intro f he ho hp
  obtain ⟨R,hr,hj,b,hk,hb,hb',v,hv,hv',_,hw,hc⟩ :=
    marked_restriction (X := row_rep P p) (Y := repAt p i)
      ht hT (row_smooth P p) hi.smooth hu f he ho hp
  exact ⟨R,hr,hj,b,hk,hb,hb',v,hv,hv',hw,hc⟩

end BMSZ.Theory.Paper.Howe
