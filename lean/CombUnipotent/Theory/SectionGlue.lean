import CombUnipotent.Theory.SectionFull

/-! # Descend smoothness from the open translates meeting all parabolic cosets -/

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

open Analysis.OpenCell.Compact.Extension (order)
variable [TopologicalSpace G] [TopologicalSpace H] {i : H →* G}
  {D : Set (ℝ → H)} {Z : Set (ℝ → G)} {Q : Subgroup G}

/-- The subgroup is open. Its real one-parameter directions are the
directions of the ambient group in the given coordinates. -/
structure Directions (i : H →* G) (D : Set (ℝ → H)) (Z : Set (ℝ → G)) : Prop where
  cont : Continuous i
  openMap : IsOpenMap i
  map : ∀ d ∈ D, i ∘ d ∈ Z
  lift : ∀ z ∈ Z, ∃ d ∈ D, i ∘ d = z

def Covers (Q : Subgroup G) (i : H →* G) : Prop :=
  ∀ a : G, ∃ (q : Q) (h : H), a = q.val * i h

namespace Directions
variable (p : Directions i D Z) (cover : Covers Q i) [IsTopologicalGroup G]
include p cover

theorem continuous {f : G → ℂ}
    (h : ∀ q : Q, Continuous fun x ↦ f (q.val * i x)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨q,x,rfl⟩ := cover a
  have ho : IsOpenMap (fun x ↦ q.val * i x) :=
    (isOpenMap_mul_left _).comp p.openMap
  apply Tendsto.mono_left _ (ho.nhds_le x)
  exact tendsto_map'_iff.mpr (h q).continuousAt

theorem descend {f : G → ℂ} {n : ℕ}
    (h : ∀ q : Q, order D (fun x ↦ f (q.val * i x)) n) : order Z f n := by
  induction n generalizing f with
  | zero => exact p.continuous cover h
  | succ n ih =>
    refine ⟨p.continuous cover (fun q ↦ (h q).1),?_⟩
    intro z hz
    obtain ⟨d,hd,rfl⟩ := p.lift z hz
    let F (a : G) (t : ℝ) := f (a * i (d t))
    let g (a : G) := deriv (F a) 0
    have loc (q : Q) : order D (fun x ↦ g (q.val * i x)) n ∧
        ∀ x : H, HasDerivAt (F (q.val * i x)) (g (q.val * i x)) 0 := by
      obtain ⟨r,hr,he⟩ := (h q).2 d hd
      have hh (x : H) : HasDerivAt (F (q.val * i x)) (r x) 0 := by
        simpa only [F,map_mul,mul_assoc] using he x
      have eq : (fun x ↦ g (q.val * i x)) = r := funext fun x ↦ (hh x).deriv
      exact ⟨eq.symm ▸ hr,fun x ↦ by rw [congrFun eq x]; exact hh x⟩
    refine ⟨g,ih (fun q ↦ (loc q).1),fun a ↦ ?_⟩
    obtain ⟨q,x,rfl⟩ := cover a
    exact (loc q).2 x

theorem smooth {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] {f : G → E}
    (h : ∀ q : Q, Smooth D (fun x ↦ f (q.val * i x))) : Smooth Z f :=
  fun l n ↦ p.descend cover (fun q ↦ h q l n)

end Directions
end SmoothInduction

end BMSZ.Theory
