import CombUnipotent.Theory.SectionCosets

/-! # Restriction and zero extension along the determinant-one coset -/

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

namespace Fibre
variable (c : Fibre S S') (k : Kernel i δ)

def localMap (a : G) : Y'.V →L[ℂ] X.V :=
  if h : δ a = 1 then
    c.e.symm.toContinuousLinearMap.comp (value S' ((k.range a).mp h).choose)
  else 0

theorem here (x : H) (v : Y'.V) :
    c.localMap k (i x) v = c.e.symm (S'.realize v x) := by
  rw [localMap,dite_eq_left (k.even x)]
  have h := (k.range (i x)).mp (k.even x)
  rw [k.embedding.injective h.choose_spec]
  rfl

theorem away {a : G} (h : δ a ≠ 1) (v : Y'.V) : c.localMap k a v = 0 := by
  rw [localMap,dite_eq_right h]
  rfl

theorem compatible (p : ∀ q : Q, δ q.val = 1) (v : Y'.V) :
    Covariant S (fun a ↦ c.localMap k a v) := by
  intro q a
  change c.localMap k (q.val * a) v = weight S q (c.localMap k a v)
  by_cases h : δ a = 1
  · obtain ⟨x,rfl⟩ := (k.range _).mp h
    obtain ⟨b,hb⟩ := (k.range _).mp (p q)
    let u : Q.comap i := ⟨b,show i b ∈ Q by rw [hb];exact q.property⟩
    have he : toQ Q i u = q := Subtype.ext hb
    rw [← hb,← map_mul,c.here,c.here,← he]
    exact c.back v u x
  · rw [c.away k (by rwa [map_mul,p,one_mul]),c.away k h,map_zero]

theorem extension [IsTopologicalGroup G] [IsTopologicalGroup H]
    (m : Full S (lines G)) (n : Full S' (lines H)) (p : ∀ q : Q, δ q.val = 1) :
    ∃ E : Y'.V →L[ℂ] Y.V, ∀ v a, S.realize (E v) a = c.localMap k a v := by
  apply m.lift n.complete (c.localMap k) _ (c.compatible k p)
  intro v
  apply k.extend_smooth
  · have he : (fun a ↦ c.localMap k a v) ∘ i =
        c.e.symm.toContinuousLinearMap ∘ S'.realize v := funext fun x ↦ c.here k x v
    rw [he]
    exact (n.smooth v).comp _
  exact fun a h ↦ c.away k h v

end Fibre
end SmoothInduction

end BMSZ.Theory
