import CombUnipotent.Theory.SectionWeight
import CombUnipotent.Theory.SectionGlue

/-! # Extend a section from an open subgroup when G equals Q times that subgroup -/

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
    {D : Set (ℝ → H)} {Z : Set (ℝ → G)}
    {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K} {A : Decomposition Q dk}
    {X : Action M} {Y : Action G} {S : Sections A X Y}

def toQ (Q : Subgroup G) (i : H →* G) (b : Q.comap i) : Q := ⟨i b.val,b.property⟩

def OnSubgroup (S : Sections A X Y) (i : H →* G) (f : H → X.V) : Prop :=
  ∀ (b : Q.comap i) (h : H), f (b.val * h) = weight S (toQ Q i b) (f h)

namespace OnSubgroup
variable {f : H → X.V} (c : OnSubgroup S i f)
  (dense : DenseRange (value S 1))
include c dense

omit [TopologicalSpace H] in
theorem agree {q r : Q} {x y : H} (h : q.val * i x = r.val * i y) :
    weight S q (f x) = weight S r (f y) := by
  have hj : i (x*y⁻¹) = q.val⁻¹ * r.val := by
    rw [map_mul,map_inv,eq_inv_mul_iff_mul_eq,← mul_assoc,h,mul_inv_cancel_right]
  let b : Q.comap i := ⟨x*y⁻¹,show i (x*y⁻¹) ∈ Q by rw [hj]; exact (q⁻¹ * r).property⟩
  have he : x = b.val*y := (inv_mul_cancel_right x y).symm
  have hh : q * toQ Q i b = r :=
    Subtype.ext (show q.val * i (x*y⁻¹) = r.val by rw [hj,mul_inv_cancel_left])
  rw [he,c,← weight_mul dense,hh]

theorem extend [IsTopologicalGroup G] (m : Full S Z)
    (p : Directions i D Z) (cover : Covers Q i) (hf : Smooth D f) :
    ∃ y, ∀ x, S.realize y (i x) = f x := by
  choose q h eq using (fun x ↦ cover x)
  let F (a : G) := weight S (q a) (f (h a))
  have desc (r : Q) (x : H) : F (r.val * i x) = weight S r (f x) :=
    c.agree dense (eq _).symm
  have hs : Smooth Z F := by
    apply p.smooth cover
    intro r
    simp only [desc]
    exact hf.comp (weight S r)
  have hc : Covariant S F := by
    intro r a
    obtain ⟨b,x,rfl⟩ := cover a
    change F (r.val * (b.val * i x)) = weight S r (F (b.val * i x))
    rw [← mul_assoc,← Subgroup.coe_mul,desc,desc,weight_mul dense]
  obtain ⟨y,hy⟩ := m.onto F hs hc
  refine ⟨y,fun x ↦ ?_⟩
  rw [hy]
  simpa only [Subgroup.coe_one,one_mul,weight_one dense] using desc 1 x

end OnSubgroup
end SmoothInduction

end BMSZ.Theory
