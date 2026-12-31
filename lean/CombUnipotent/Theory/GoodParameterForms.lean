import CombUnipotent.Theory.GoodParameterKey
import CombUnipotent.Theory.GoodParameterSymmetry

/-! # Harish-Chandra data chosen once per real form -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

/-- Coordinates attached to a group, with no partition, ideal or cycle.
The Harish-Chandra evaluation is given on Cartan coordinates of the
right length. The Pfaffian generator is zero in rank zero and away
from even orthogonal type. -/
structure RealForm (D : LocalData) (M : Models) (s : Kind) (z : Signs) where
  base : ClassicalGroup
  kind : base.sig.kind = s
  signs : (base.sig.p, base.sig.q) = z
  group : base.G ≃* M.G base.sig.kind (base.sig.p,base.sig.q)
  cover : base.CoverData
  R : Type
  [ring : Ring R]
  [alg : Algebra ℂ R]
  /-- Comparison with the enveloping algebra before choosing a partition or a character. -/
  presentation : R ≃ₐ[ℂ] Paper.JAMS.Family.GroupUEA base
  Z : Type
  dirs : Directions base.G R
  add : ∀ r u v, dirs.curve r (u + v) = dirs.curve r u * dirs.curve r v
  neg : ∀ r u, dirs.curve r (-u) = (dirs.curve r u)⁻¹
  center : Center base.sig Z R
  F : Central.Extension R Z
  input : ∀ i, (F.inv i).val = center.incl i
  hc : ∀ l : List ℂ, l.length = base.sig.dim / 2 → TypeAPacket.Character R
  eval : ∀ l h i, hc l h (F.inv i) = center.eval l i
  product : ∀ l h, hc l h F.w ^ 2 =
    if (s = .D ∨ s = .Dstar) ∧ base.sig.dim ≠ 0 then l.prod ^ 2 else 0
  adj : ∀ g, Annihilator.Adjoint dirs g
  fixed : ∀ g i, (adj g).ad (center.incl i) = center.incl i
  pfaffian : ∀ g, (adj g).ad F.w.val =
    LinearMap.det (base.matrix.rep (base.native.cover.proj g)).val.toLinearMap • F.w.val

attribute [instance] RealForm.ring RealForm.alg

variable {D : LocalData} {M : Models} {s : Kind} {z : Signs}

/-- The same defining-space comparison works at every Cartan list. -/
theorem RealForm.duflo (f : RealForm D M s z) : TypeAPacket.Duflo f.R :=
  Paper.JAMS.Family.group_duflo f.base f.presentation

/-- Reindex the same coordinates by the domain of the packet comparisons. -/
def RealForm.reindex (f : RealForm D M s z) (E : LocalData) : RealForm E M s z :=
  {f with base := f.base}

/-- Only signatures occurring in good parity require a model. -/
abbrev Catalog (D : LocalData) (M : Models) :=
  ∀ s z, Parameter.Valid s z → RealForm D M s z

namespace Catalog
variable (b : Catalog D M) (k : Parameter)

abbrev realForm := b k.s k.z k.valid

theorem size : (b.realForm k).base.sig.dim = k.z.1 + k.z.2 :=
  congrArg (fun q : Signs ↦ q.1 + q.2) (b.realForm k).signs

theorem dimension : ((b.realForm k).base.sig.dim : ℝ) =
    (k.xs.sum : ℝ) + (b.realForm k).base.sig.kind.shift := by
  rw [b.size,(b.realForm k).kind,k.dimension]

theorem rank : (Center.point (Neutral.values k.xs)).length =
    (b.realForm k).base.sig.dim / 2 := by rw [b.size,k.rank]

def character : TypeAPacket.Character (b.realForm k).R :=
  (b.realForm k).hc (Center.point (Neutral.values k.xs)) (b.rank k)

theorem coordinate : b.character k (b.realForm k).F.w ^ 2 =
    if ((b.realForm k).base.sig.kind = .D ∨ (b.realForm k).base.sig.kind = .Dstar) ∧
        k.xs ≠ [] then Pfaffian.value k.xs ^ 2 else 0 := by
  rw [character,(b.realForm k).product,(b.realForm k).kind]
  by_cases h : k.s = .D ∨ k.s = .Dstar
  · have hs : (b.realForm k).base.sig.dim = k.xs.sum := by
      rw [b.size,k.form.dimension]
      rcases h with e|e <;> rw [e] <;> rfl
    have hn : k.xs.sum = 0 ↔ k.xs = [] := by
      refine ⟨fun hz ↦ ?_,fun e ↦ by rw [e,List.sum_nil]⟩
      cases e : k.xs with
      | nil => rfl
      | cons x xs =>
        have hp := k.orbit.positive x (by simp [e])
        rw [e,List.sum_cons] at hz
        omega
    simp only [hs,ne_eq,hn,Pfaffian.value]
  simp [h]

end Catalog

end BMSZ.Theory.GoodParameter
