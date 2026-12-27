import CombUnipotent.Theory.GoodOriginPairing

/-! # The geometric orbit at every small painted stage -/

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

variable {S : Stage} {xs : DualPart} {p : Paint xs} (a : p.Realizes S) (hd : S.sig.dim ≤ 1)

theorem single {ys : DualPart} (h : ys.sum ≤ 1) (hp : ∀ z ∈ ys, 0 < z) (n : ℕ) :
    (ys.drop (n+1)).sum = 0 := by
  cases ys with
  | nil => simp
  | cons z zs =>
    have h₁ := hp z (by simp)
    rw [List.sum_cons] at h
    cases zs with
    | nil => simp
    | cons y ys =>
      have h₂ := hp y (by simp)
      rw [List.sum_cons] at h
      omega

include a hd in
theorem columns : HasColumns (0 : Module.End ℂ S.V) (SquareRoot.orbit p) := by
  have hs : S.sig.dim = p.sign.1 + p.sign.2 := by
    rw [← a.sign]
    rfl
  have q := bvCols_spec (paintedInput p)
  have he := hs.trans ((paintedForm p).dimension.trans q.dimension.symm)
  rw [targetOrbit]
  rintro (_|n)
  · rw [Orbit.rank_zero (0 : Module.End ℂ S.V),S.dimension_eq,he,List.drop_zero]
  rw [single (he.symm.trans_le hd) q.positive n]
  simp [powerRank]

variable {D : LocalData} [LocalAssumptions D] {M : Models} (b : Catalog D M)

theorem origin (t : Paint xs) (h : (b.stages.obj t).sig.dim ≤ 1)
    (r : Reduced (b.covers t) h (SquareRoot.orbit t))
    (tests : OrbitFrame (b.stages.obj t)) (reg : tests ∈ D.orbitFrames (b.stages.obj t)) :
    Nonempty (Catalog.Origin D (b.stages.obj t)) := by
  refine ⟨⟨tests,reg,?_⟩⟩
  intro Y v hc
  rw [b.cycles t]
  exact read v _ h (fun n ↦ (columns (b.stages.labels t) h n).le) r hc

end BMSZ.Theory.GoodOrigin
