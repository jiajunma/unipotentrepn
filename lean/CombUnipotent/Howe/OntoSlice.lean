import CombUnipotent.Howe.OpenCoefficient
import CombUnipotent.Howe.PairSlices

/-!
# Surjectivity of any fixed nonzero slice

Test the closed image on its quotient. An annihilator defines a
reverse slice with image in a proper hyperplane of the simple factor.
Its equivariance forces this reverse slice to vanish identically.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair.Slices
open BMSZ.Howe InducedUnitary

variable {P : Pair} {X : Action P.source.G} {Y : Action P.target.G}
  (c : P.Slices X Y)

theorem reverse_zero (sx : X.Simple) (L : X.V →L[ℂ] ℂ)
    {y : X.V} (hy : L y = 1) (M : Y.V →L[ℂ] ℂ)
    (h : ∀ w, M (c.B L w) = 0) (w : P.W.V) : c.A M w = 0 := by
  by_contra hn
  have he : orbit (operators X) (c.A M w) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change L (X.act g (c.A M w)) = 0
    have ha : X.act g (c.A M w) = c.A M (P.W.act (1,g) w) := by
      rw [c.covA,map_one]
      rfl
    rw [ha,← c.transpose,h]
  have hk := (orbit (operators X) (c.A M w)).topologicalClosure_minimal he L.isClosed_ker
  rw [simple_orbit (operators X) sx.2 hn] at hk
  exact one_ne_zero (hy.symm.trans (show L y = 0 from hk (Submodule.mem_top (x := y))))

end BMSZ.Theory.GoodCoinvariant.Pair.Slices

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory Theory.GoodCoinvariant Theory.InducedUnitary Symplectic
open QuotientDual BMSZ.Howe

variable {S A : ClassicalGroup} {P : SchrödingerPair S A}
  {X U : Action A.G} {Y : Action S.G} (b : P.howePair.OpenJoint U Y)

theorem onto_slice (sx : X.Simple) (hy : CasselmanWallach P.target (operators Y))
    (c : P.howePair.Slices X Y) (hb : ∀ u, ∃ K, ∀ w, b.restrict.B u w = c.B K w)
    (L : X.V →L[ℂ] ℂ) {y : X.V} (hl : L y = 1) : Function.Surjective (c.B L) := by
  have := hy.poly
  let q : Model P.dim →L[ℂ] Y.V := ⟨c.B L,c.contB L⟩
  have ht (g z) : q (P.targetOperators g z) = operators Y g (q z) := c.target_act g L z
  let D := LinearMap.range q.toLinearMap
  have hc : IsClosed (D : Set Y.V) := closed_image P.target P.target_moderate hy q ht
  have := Moment.separating_quotient hc
  have hd : D = ⊤ := by
    apply b.dense_values D hc
    intro u w
    obtain ⟨K,hk⟩ := hb u
    rw [hk]
    apply (Submodule.Quotient.mk_eq_zero D).mp
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro M
    let N := M.comp D.mkQL
    have h (w) : N (c.B L w) = 0 :=
      (congrArg M ((Submodule.Quotient.mk_eq_zero D).mpr
        (show c.B L w ∈ D from LinearMap.mem_range_self q.toLinearMap w))).trans (map_zero M)
    change N (c.B K w) = M 0
    rw [c.transpose,c.reverse_zero sx L hl N h,map_zero,map_zero]
  exact LinearMap.range_eq_top.mp (show LinearMap.range (c.B L) = ⊤ from hd)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
