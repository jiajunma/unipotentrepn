import CombUnipotent.AC.OrbitGeometricScalar
import CombUnipotent.AC.OrbitIntersectParts
import CombUnipotent.AC.OrbitIntersectExtension
import CombUnipotent.AC.OrbitIntersectElementary
import CombUnipotent.AC.OrbitIntersectAway
import CombUnipotent.AC.OrbitCompareUnique

/-! # Comparison on a closed complement within the support bound
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B R : Type} [Field k] [CommRing B] [Algebra k B] [Ring R] [Algebra k R]
    (ι : B →ₐ[k] R) (x : B →ₐ[k] k)
variable (D : ModuleCat.{0} R → Prop)

/-- Only objects in the ambient class and missing the chosen point. -/
def complement (X : ModuleCat.{0} R) : Prop :=
  D X ∧ vanishes (denominators ι x) X

variable {D}

theorem complement_parts (hd : subquotients D) : subquotients (complement ι x D) :=
  intersection_parts hd (vanishes_parts _)

theorem complement_extensions : extensionsIn D (complement ι x D) :=
  intersection_extensions (vanishes_extensions _)

theorem complement_zero (hz : ∀ U : ModuleCat.{0} R, Subsingleton U → D U)
    (U : ModuleCat.{0} R) (h : Subsingleton U) : complement ι x D U :=
  ⟨hz _ h, vanishes_zero _ _ h⟩

theorem complement_comparison [IsAlgClosed k] (hd : subquotients D)
    (hfin : ∀ U, D U → finiteOver ι U)
    {Y : ModuleCat.{0} R} (hy : D Y) (ht : elementary (complement ι x D) Y)
    (U : ModuleCat.{0} R) (hu : D U) (f g : U →ₗ[R] Y)
    (hf : away (complement ι x D) f) (hg : away (complement ι x D) g) :
    ∃ a : Y ≃ₗ[R] Y, complement ι x D (ModuleCat.of R (f - a.toLinearMap.comp g).range) := by
  obtain ⟨a,ha⟩ := geometric_scalar ι x (hfin U hu) (hfin Y hy) (intersection_elementary hy ht)
    f g (intersection_away f hf) (intersection_away g hg)
  exact ⟨a, (hd.2 Y hy _).1, ha⟩

end BMSZ.AC.Orbit
