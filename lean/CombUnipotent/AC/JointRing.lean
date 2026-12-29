import CombUnipotent.AC.Partners
import CombUnipotent.AC.Projection
import CombUnipotent.Homogeneous.OrbitAlgebra

/-! # The joint stabilizer is closed in the product of the two covers -/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}

open Homogeneous

variable {i : (orbitRanks Q ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

def jointRing (s : Cover G Q) (t : Cover H P) (f : W →ₗ[ℂ] V) :
    CoordAlg ℂ (joint s t f) :=
  symbols (fun u : joint s t f ↦
    combined (Stabilizer.coordinates s) (Stabilizer.coordinates t) u.val)

section
omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- Test $gf=fk$ with all vectors and linear forms. -/
theorem closed (s : Cover G Q) (t : Cover H P) (f : W →ₗ[ℂ] V) :
    ClosedCoordinates (productRing (coverRing s) (coverRing t))
      (Subtype.val : joint s t f → G × H) := by
  rintro ⟨g,k⟩ h
  refine ⟨⟨(g,k),?_⟩,rfl⟩
  intro v
  apply Fock.dual_ext
  intro ℓ
  let p : G → ℂ := fun a ↦ ℓ (s.rep a (f v))
  let q : H → ℂ := fun b ↦ ℓ (f (t.rep b v))
  have hp : p ∈ coverRing s :=
    matrix_polynomial s (ℓ.comp (LinearMap.applyₗ (f v)))
  have hq : q ∈ coverRing t :=
    matrix_polynomial t ((ℓ.comp f).comp (LinearMap.applyₗ v))
  have hsub : (fun x : G × H ↦ p x.1 - q x.2) ∈ productRing (coverRing s) (coverRing t) :=
    Subalgebra.sub_mem _ (product_left hp _) (product_right _ hq)
  apply sub_eq_zero.mp
  apply h ⟨_,hsub⟩
  intro u
  exact sub_eq_zero.mpr (congrArg ℓ (u.prop v))

theorem inclusion (s : Cover G Q) (t : Cover H P) (f : W →ₗ[ℂ] V) :
    RegularPull (jointRing s t f) (productRing (coverRing s) (coverRing t))
      (Subtype.val : joint s t f → G × H) := by
  unfold coverRing
  rw [← combined_eq]
  exact restrict_regular _ _

theorem fst_regular (s : Cover G Q) (t : Cover H P) (f : W →ₗ[ℂ] V) :
    RegularPull (jointRing s t f) (coverRing s) (fun u ↦ u.val.1) :=
  (RegularPull.fst _ _).comp (inclusion s t f)

theorem snd_regular (s : Cover G Q) (t : Cover H P) (f : W →ₗ[ℂ] V) :
    RegularPull (jointRing s t f) (coverRing t) (fun u ↦ u.val.2) :=
  (RegularPull.snd _ _).comp (inclusion s t f)

end

theorem joint_coords (hs : ClassicalCover s) (ht : ClassicalCover t) (f : W →ₗ[ℂ] V) :
    GroupCoords (jointRing s t f) := by
  have h := (cover_group hs).prod (cover_group ht)
  have hc := closed s t f
  unfold coverRing at h hc
  rw [← combined_eq] at h hc
  exact h.closed_subgroup _ hc

/-- Regularity in the actual target stabilizer coordinates is detected
after pullback to the joint stabilizer. -/
theorem descend_snd (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hf : f ∈ incident P Q i j) (hp : Partners s t i j f)
    {F : At t j → ℂ} (h : (fun u ↦ F (snd s t hf u)) ∈ jointRing s t f) :
    F ∈ symbols (fun k : At t j ↦ Stabilizer.coordinates t k.val) :=
  descend (joint_coords hs ht f) (stabilizer_group _ j ht) (snd s t hf)
    (RegularPull.symbols_of (fun a ↦ snd_regular s t f (symbol_mem _ a))) (onto hf hp) h

end BMSZ.AC.Joint
