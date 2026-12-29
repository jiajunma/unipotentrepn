import CombUnipotent.Howe.CenterComponents

/-!
# The indexed subalgebra and full isometry invariants

When the Pfaffian is inactive, the indices enumerate the entire
center. In positive even orthogonal dimension the middle exchange
distinguishes the two parts of the quadratic extension.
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

theorem indexed_inactive
    (hn : ¬ ((s = .D ∨ s = .Dstar) ∧ f.base.sig.dim ≠ 0))
    (h : f.base.space.ε = 1 → Odd (finrank ℂ f.base.V) ∨ finrank ℂ f.base.V = 0) :
    Set.range f.center.incl = (realInvariants u.realization : Set f.R) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    rw [← f.input]
    exact chart_inactive u h _
  intro hx
  let X : Subalgebra.center ℂ f.R := ⟨x,Subalgebra.mem_center_iff.mpr
    fun y ↦ (realInvariants_central u.realization hx y).eq.symm⟩
  obtain ⟨i,hi⟩ := u.indexes X (indexed_zero X (inactive_pfaffian u hn))
  exact ⟨i,(f.input i).symm.trans (congrArg Subtype.val hi)⟩

theorem indexed_even
    (o : Orthogonal f.base.space f.base.sig.dim)
    (a : OrthogonalChart o (skewElement u.realization) u.roots)
    (ht : (s = .D ∨ s = .Dstar) ∧ f.base.sig.dim ≠ 0)
    (hm : Even f.base.sig.dim) (hε : f.base.space.ε = 1) :
    Set.range f.center.incl = (realInvariants u.realization : Set f.R) := by
  have hp : 0 < f.base.sig.dim/2 := by
    obtain ⟨k,hk⟩ := hm
    omega
  let i : Fin f.base.sig.dim := ⟨f.base.sig.dim/2 - 1,by omega⟩
  have hi : i.val + 1 = f.base.sig.dim/2 := by dsimp only [i];omega
  let g := swapLines o i
  have he : ReflectsLast u (chartTwist u.realization g) :=
    last_reflection u o a i hm hi hε
  have hd := he.moves ht hp
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    rw [← f.input]
    exact chart_by_reflection u g hd _ (he.fixes hp j)
  intro hx
  let X : Subalgebra.center ℂ f.R := ⟨x,Subalgebra.mem_center_iff.mpr
    fun y ↦ (realInvariants_central u.realization hx y).eq.symm⟩
  have hf := (realInvariants_twists u.realization x).mp hx g
  obtain ⟨j,hj⟩ := u.indexes X (fixed_extra u (he.fixes hp) hd X hf)
  exact ⟨j,(f.input j).symm.trans (congrArg Subtype.val hj)⟩

end BMSZ.Howe.CenterIndex
