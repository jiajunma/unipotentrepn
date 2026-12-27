import CombUnipotent.Analysis.SphericalRootsNative
import CombUnipotent.Analysis.SphericalRootsWordRank

/-! # Spherical estimates on native matrix groups from simple-root data alone -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity ClassicalSpace Polar Polar.Lie Polar.Tangent MeasureTheory
open scoped Matrix.Norms.Operator

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {T : Frame R m K B} {A : Axis G R} {J : Subgroup G}

def SimpleData (V : Realization A T) (J : Subgroup G) (E : Germ A o)
    (h : Monotone (w o (height R))) : Prop :=
  ∀ P : Simple R, ∃ p : Letter (E.chart h) J, p.factor.root = P ∧ Immersed T V.proj p.map

namespace SimpleData
variable {V : Realization A T} {E : Germ A o} {h : Monotone (w o (height R))}
    (S : SimpleData V J E h)

include S in
theorem exists_word : Nonempty (RootWord V J E h) := by
  obtain ⟨ps,hz,ha,hd⟩ := Raw.longest (fun p : Letter (E.chart h) J ↦
    Immersed T V.proj p.map) S
  obtain ⟨p,hp⟩ := Raw.permutation ps ha hd
  obtain ⟨P,he,hi⟩ := Raw.permuted ps p (Raw.immersion ps ha hz)
  refine ⟨ps,p,hp,Raw.opposition ps p hp,P.D,?_,hi⟩
  have hd := P.deriv
  rw [he] at hd
  exact hd

def word := Classical.choice S.exists_word

end SimpleData

namespace Native
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {C : ClassicalSpace U} {M : C.MatrixModel G} [T2Space G]
  (h : Matched C R) (hn : M.Native)

abbrev Elementary :=
  SimpleData (realization M h.seed (basis h) hn) M.compact (nativeGerm h hn) (sorted R)

def Components : Prop := ∀ S : Set G, IsClopen S → S.Nonempty →
    ∃ k : M.compact, (k:G) ∈ S ∧ ∀ s : ℝ, Commute (h.seed.radial M (s • height R)) (k:G)

def ofSimple (S : Elementary h hn) (hc : Components (M := M) h) : Setup M R where
  matched := h
  native := hn
  word := S.word
  meets U hu he := by
    obtain ⟨k,hk,hs⟩ := hc U hu he
    exact ⟨⟨k,((nativeGerm h hn).compact_iff (sorted R) _).mpr ⟨k.property,hs⟩⟩,hk⟩

def ofConnected [ConnectedSpace G] (S : Elementary h hn) : Setup M R :=
  ofSimple h hn S (fun _ hc he ↦ ⟨1,by rw [hc.eq_univ he]; exact Set.mem_univ _,by simp⟩)

end Native
end BMSZ.Analysis.Positive.ClassicalRoots
