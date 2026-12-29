import CombUnipotent.Howe.CenterEquality

/-!
# Identification for all six real signatures

The parity and symmetry type come from the signature of the
actual cover. Empty spaces need no coordinate at which a reflection
could be made.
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

open Theory.Paper.JAMS

theorem orthogonal_kind (S : ClassicalGroup) :
    S.space.ε = 1 ↔ Theory.Paper.JAMS.family S.sig.kind = .orthogonal := by
  rw [S.native.matched.eps]
  cases e : S.sig.kind <;> norm_num [Polar.Lie.sign,Polar.Lie.diagonal,e,Theory.Paper.JAMS.family]

theorem even_kind (a : Signature) (h : a.kind = .D ∨ a.kind = .Dstar) : Even a.dim := by
  have h' := a.valid
  rw [Nat.even_iff,Signature.dim]
  rcases h with h|h <;> simp only [h,Valid] at h' <;> omega

theorem odd_kind (a : Signature) (h : Theory.Paper.JAMS.family a.kind = .orthogonal)
    (hn : ¬ ((a.kind = .D ∨ a.kind = .Dstar) ∧ a.dim ≠ 0)) :
    Odd a.dim ∨ a.dim = 0 := by
  have h' := a.valid
  rw [Nat.odd_iff,Signature.dim]
  cases e : a.kind <;> simp [e,Theory.Paper.JAMS.family,Valid,Signature.dim] at h hn h' <;> omega

theorem indexed_center (h : NormalizedChart u.harishChandra) :
    Set.range f.center.incl = (realInvariants u.realization : Set f.R) := by
  by_cases ht : (s = .D ∨ s = .Dstar) ∧ f.base.sig.dim ≠ 0
  · have hd : f.base.sig.kind = .D ∨ f.base.sig.kind = .Dstar := by rw [f.kind];exact ht.1
    have ho : Theory.Paper.JAMS.family f.base.sig.kind = .orthogonal := by
      rcases hd with e|e <;> rw [e] <;> rfl
    rw [NormalizedChart,ite_eq_left ho] at h
    obtain ⟨o,h⟩ := h
    exact indexed_even u o h ht (even_kind _ hd) ((orthogonal_kind _).mpr ho)
  apply indexed_inactive u ht
  intro he
  have ho := (orthogonal_kind _).mp he
  rw [NormalizedChart,ite_eq_left ho] at h
  obtain ⟨o,_⟩ := h
  rw [o.dim]
  apply odd_kind f.base.sig ho
  rw [f.kind]
  exact ht

end BMSZ.Howe.CenterIndex
