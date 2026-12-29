import CombUnipotent.Howe.CenterSign

/-!
# Action of the actual isometry on the two projections

Conjugation by the middle exchange preserves the triangular
annihilators. It negates the last Cartan coordinate and leaves
the prescribed shift unchanged, in the given real presentation.
-/

noncomputable section
namespace BMSZ.Howe.CenterIndex
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.RootDensity
open Theory Theory.GoodOscillator Theory.Paper.Howe BMSZ.Howe.CenterTransfer
open Theory.GoodCoinvariant Theory.GoodParameter Theory.GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open BMSZ.Howe.JointTest
variable {D : LocalData} {M : Models} {s : Kind} {z : Orbit.Signs} {f : RealForm D M s z}
  (u : AtGroup f)

open BMSZ.AC

theorem last_reflection
    (o : Orthogonal f.base.space f.base.sig.dim)
    (a : OrthogonalChart o (skewElement u.realization) u.roots)
    (i : Fin f.base.sig.dim) (hm : Even f.base.sig.dim)
    (hi : i.val + 1 = f.base.sig.dim/2) (hε : f.base.space.ε = 1) :
    ReflectsLast u (chartTwist u.realization (swapLines o i)) := by
  let σ := chartTwist u.realization (swapLines o i)
  intro l t hl F hf
  constructor
  · change F (σ 1) = _
    rw [map_one,hf.unit]
  · intro x y
    obtain ⟨X,e,hx⟩ := a.pos x
    have hy : σ x.val ∈ u.roots.upper := by
      unfold σ
      rw [← e,twist_skew]
      exact (a.upper _).mpr (switch_upper o i hm hi hε X hx)
    change F (σ (y * x.val)) = _
    rw [map_mul]
    exact hf.pos ⟨_,hy⟩ _
  · intro x y
    obtain ⟨X,e,hx⟩ := a.neg x
    have hy : σ x.val ∈ u.roots.lower := by
      unfold σ
      rw [← e,twist_skew]
      exact (a.lower _).mpr (switch_lower o i hm hi hε X hx)
    change F (σ (x.val * y)) = _
    rw [map_mul]
    exact hf.neg ⟨_,hy⟩ _
  intro x y
  obtain ⟨X,e,hx⟩ := a.diag x
  let Z := Isometry.adjoint (swapLines o i) X
  let d : u.roots.torus := ⟨_,(a.torus Z).mpr (switch_diagonal o i X hx)⟩
  have he : σ x.val = d.val := by rw [← e];exact twist_skew _ _ _
  change F (σ (y * x.val)) = _ * F (σ y)
  rw [map_mul,he,hf.shift,sign_weight o i a hm hi hε x d X e rfl l hl t]

end BMSZ.Howe.CenterIndex
