import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

/-! # Coordinate transport and the two generating paths -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix

theorem reindex_pairing {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (A J : Matrix ι ι ℂ) :
    (reindexAlgEquiv ℂ ℂ e) (Aᴴ * J * A) = ((reindexAlgEquiv ℂ ℂ e) A)ᴴ * (reindexAlgEquiv ℂ ℂ e) J * (reindexAlgEquiv ℂ ℂ e) A := by
  rw [map_mul, map_mul]
  rfl

theorem image_at_one {G H : Type} [Group G] [Group H] (S : Subgroup G) (p : ℝ → G)
    (hp : ∀ t, p t ∈ S) (r : S →* H) (h : p 0 = 1) :
    r ⟨p 0, hp 0⟩ = 1 := by
  exact (congrArg r (show (⟨p 0, hp 0⟩ : S) = 1 from Subtype.ext h)).trans r.map_one

theorem image_at_sum {G H : Type} [Group G] [Group H] (S : Subgroup G) (p : ℝ → G)
    (hp : ∀ t, p t ∈ S) (r : S →* H) (h : ∀ s t, p (s+t) = p s * p t) (s t : ℝ) :
    r ⟨p (s+t), hp (s+t)⟩ = r ⟨p s, hp s⟩ * r ⟨p t, hp t⟩ := by
  rw [← map_mul]
  exact congrArg r (Subtype.ext (h s t))

theorem image_generated {G H : Type} [Group G] [Group H] (S : Subgroup G) (p q : ℝ → G)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S)
    (hs : S = Subgroup.closure (Set.range p ∪ Set.range q)) (r : S →* H) (x : S) :
    r x ∈ Subgroup.closure (Set.range (fun t ↦ r ⟨p t, hp t⟩) ∪ Set.range (fun t ↦ r ⟨q t, hq t⟩)) := by
  let T := Subgroup.closure (Set.range (fun t ↦ r ⟨p t, hp t⟩) ∪
    Set.range (fun t ↦ r ⟨q t, hq t⟩))
  let U := T.comap r
  have h : S ≤ U.map S.subtype := by
    calc
      S = Subgroup.closure (Set.range p ∪ Set.range q) := hs
      _ ≤ U.map S.subtype := by
        apply (Subgroup.closure_le _).mpr
        rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
        · refine ⟨⟨p t, hp t⟩, ?_, rfl⟩
          change r ⟨p t, hp t⟩ ∈ T
          exact Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
        · refine ⟨⟨q t, hq t⟩, ?_, rfl⟩
          change r ⟨q t, hq t⟩ ∈ T
          exact Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)
  obtain ⟨y, hy, he⟩ := h x.property
  have hxy : y = x := Subtype.ext he
  subst y
  exact hy

end BMSZ.Theory.Paper.JAMS.RankTwo
