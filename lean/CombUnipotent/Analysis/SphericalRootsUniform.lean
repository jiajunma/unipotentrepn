import CombUnipotent.Analysis.SphericalRootsTorus

/-! # The common tangent frame as input for the spherical estimates -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}
  {V : Realization A T} {J : Subgroup G}

/-- The compact and radial paths and real frame are the same as for
the Cartan formula. Only the compact metric is additional. -/
structure Adapted (V : Realization A T) (J : Subgroup G) where
  compact : ∀ k : J, V.proj k ∈ K
  orthogonal : Directions.Orthogonal T
  arc : T.Arc (right R m)
  radial : T.Radial (V.proj ∘ A.a)

namespace Adapted
variable (P : Adapted V J)

def directions : Directions T (V.proj ∘ A.a) where
  arc := P.arc
  radial := P.radial
  scales := V.scales
  zero := by rw [Function.comp_apply,A.zero,map_one]
  neg t := by rw [Function.comp_apply,Function.comp_apply,A.neg,map_inv]

omit [IsTopologicalGroup H] in
include P in
theorem torus (k : J) (hk : ∀ s : ℝ, Commute (A.a (s • height R)) (k:G)) (t) :
    ∃ s, (k:G) * A.a t * (k:G)⁻¹ = A.a s := by
  have hc := (hk 1).map V.proj
  rw [one_smul] at hc
  obtain ⟨s,hs⟩ := P.directions.normalize P.orthogonal ⟨V.proj k,P.compact k⟩ hc t
  exact ⟨s,V.lift k t s (fun r ↦ by rw [map_mul,map_mul,map_inv]; exact hs r)⟩

variable (U : RootPath V o) (h : Monotone (w o (height R)))

def matrix : Model (U.chart h) J (m+R.rank) where
  rep := (P.directions.representation o).comp V.proj
  cont := (P.directions.continuous o).comp V.continuous
  compact k := P.directions.orthogonal o P.orthogonal ⟨V.proj k,P.compact k⟩
  diagonal t := by
    change P.directions.representation o
      (V.proj (ClassicalRoots.axis (U.observable.germ.chart h) t)) = _
    rw [Germ.axis]
    exact P.directions.diagonal o t

include P in
theorem normal : compactPart (U.chart h) J ≤ Subgroup.normalizer (A.B : Set G) :=
  U.observable.germ.normal h P.torus

variable [SecondCountableTopology G] [T2Space G] [CompactSpace J] (u : J)
  (hu : ∀ s : ℝ, A.a (s • height R) * (u : G) = (u : G) * A.a (-(s • height R)))

def opposite : Weyl (U.chart h) J (compactPart (U.chart h) J) :=
  Weyl.canonical u (U.observable.germ.reverse h u hu) (P.normal U h)

def presentation (Q : RawWord (P.opposite U h u hu).data)
    (hg : Dense (Subgroup.closure (generators (U.chart h) u) : Set G)) :
    Presentation R A.B J n (m+R.rank) :=
  Presentation.generated (U.observable.germ.reverse h u hu) (P.normal U h) (P.matrix U h) Q hg

def presentationOfDense (Q : RawWord (P.opposite U h u hu).data)
    (hd : Dense (bigCell (U.chart h) u)) : Presentation R A.B J n (m+R.rank) :=
  ⟨o,U.chart h,P.matrix U h,u,U.observable.germ.reverse h u hu,P.normal U h,Q,hd⟩

end Adapted
end BMSZ.Analysis.Positive.ClassicalRoots
