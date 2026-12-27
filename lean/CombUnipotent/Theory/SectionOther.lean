import CombUnipotent.Theory.SectionPairing

/-! # The second open orbit as the outer conjugate of the first -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.QuotientDual Analysis.OpenCell Filter Topology
open InducedUnitary MeasureTheory

namespace SmoothInduction
variable {G H M L : Type} [Group G] [Group H] [Group M] [Group L]
variable [TopologicalSpace G] [TopologicalSpace H] {i : H →* G}
    {δ : G →* ℂ}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K} {A : Decomposition Q dk}
    {X : Action M} {Y : Action G} {S : Sections A X Y}
    {K' : Subgroup H} [MeasurableSpace K'] {dk' : Measure K'}
    {A' : Decomposition (Q.comap i) dk'} {X' : Action L} {Y' : Action H}
    {S' : Sections A' X' Y'}

variable {c : Fibre S S'} {k : Kernel i δ}

namespace Kernel
variable (r : Kernel i δ)

include r in
theorem conj_even (t : G) (x : H) : δ (t * i x * t⁻¹) = 1 := by
  rw [map_mul,map_mul,r.even,mul_one,← map_mul,mul_inv_cancel,map_one]

def conjugate (t : G) : H →* H :=
  let h (x : H) := (r.range _).mp (r.conj_even t x)
  { toFun := fun x ↦ (h x).choose
    map_one' := r.embedding.injective (by
      rw [(h 1).choose_spec,map_one,mul_one,mul_inv_cancel])
    map_mul' := fun x y ↦ r.embedding.injective (by
      rw [(h (x*y)).choose_spec,map_mul i,map_mul i,(h x).choose_spec,(h y).choose_spec]
      simp only [mul_assoc,inv_mul_cancel_left]) }

theorem conjugate_apply (t : G) (x : H) :
    i (r.conjugate t x) = t * i x * t⁻¹ := ((r.range _).mp (r.conj_even t x)).choose_spec

end Kernel

namespace OrbitMaps
variable (o : OrbitMaps c k) (t : G)

def atOther : Y.V →L[ℂ] Y'.V :=
  o.T.comp ⟨Y.act t,Y.cont t⟩

def extendOther : Y'.V →L[ℂ] Y.V :=
  ContinuousLinearMap.comp ⟨Y.act t⁻¹,Y.cont t⁻¹⟩ o.E

theorem insert (x : H) (v : Y'.V) :
    o.extendOther t (Y'.act (k.conjugate t x) v) = Y.act (i x) (o.extendOther t v) := by
  change Y.act t⁻¹ (o.E _) = Y.act (i x) (Y.act t⁻¹ (o.E v))
  rw [o.sec,k.conjugate_apply,map_mul Y.act,map_mul Y.act]
  change Y.act t⁻¹ (Y.act t (Y.act (i x) (Y.act t⁻¹ (o.E v)))) = _
  have h (w : Y.V) : Y.act t⁻¹ (Y.act t w) = w := by
    have h : Y.act (t⁻¹*t) w = w := by rw [inv_mul_cancel,map_one];rfl
    rw [map_mul] at h
    exact h
  exact h _

theorem left_other : Function.LeftInverse (o.atOther t) (o.extendOther t) := by
  intro v
  change o.T (Y.act t (Y.act t⁻¹ (o.E v))) = v
  have h : Y.act (t * t⁻¹) (o.E v) = o.E v := by rw [mul_inv_cancel,map_one];rfl
  rw [map_mul] at h
  exact (congrArg o.T h).trans (o.left v)

end OrbitMaps
end SmoothInduction

end BMSZ.Theory
