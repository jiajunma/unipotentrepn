import CombUnipotent.Theory.CentralTwist

/-! # Rank zero in the orthogonal determinant twist -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.QuotientDual Filter Topology

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a : T.A}


open FinalTwist TypeAPacket


namespace Central

theorem det_empty (hd : S.sig.kind = .D) (he : S.rows = []) (g : S.G) : det S g = 1 := by
  have hz : Module.finrank ℂ S.V = 0 := by
    rw [← S.space.gradingSignature_sum,S.native.matched.signature]
    change S.sig.dim = 0
    have hh := S.dimension
    rw [hd,he,List.sum_nil,show Kind.D.shift = 0 from rfl] at hh
    simpa using hh
  have : Subsingleton S.V := Module.finrank_zero_iff.mp hz
  let l := (S.matrix.rep (S.native.cover.proj g)).val.toLinearMap
  have hl : l = 1 := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  change LinearMap.det l = _
  rw [hl,map_one]

/-- Isomorphism with the determinant twist on the given real group. -/
def DetFixed (u : Position C S s z) (a : T.A) :=
  ∃ f : (T.rep s z a).V ≃L[ℂ] (T.rep s z a).V,
    ∀ (g : S.G) x, u.action a g (f x) = det S g • f (u.action a g x)

theorem zero_fixed (hd : S.sig.kind = .D) (he : S.rows = []) : DetFixed u a := by
  refine ⟨ContinuousLinearEquiv.refl ℂ _,fun g x ↦ ?_⟩
  rw [det_empty hd he,one_smul]
  rfl

end Central

end BMSZ.Theory
