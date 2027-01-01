import CombUnipotent.CountingProof.HeckeColumn

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance
open scoped Classical

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- An increasing simple step is a Bruhat comparison. -/
theorem simple_ascent_bruhat (i : B) {x : W} (h : cs.length x < cs.length (cs.simple i * x)) : BruhatLE cs x (cs.simple i * x) := by
  exact Relation.ReflTransGen.single ⟨h, cs.simple i, cs.isReflection_simple i, rfl⟩

end BMSZ.Counting.Hecke
