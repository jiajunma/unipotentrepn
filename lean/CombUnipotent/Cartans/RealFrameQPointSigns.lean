import CombUnipotent.Cartans.RealFrameQPoints

/-! # The imaginary-root sign at every real parameter, before taking the trace -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module RealMatrix Regular Standard
open Cartans Diagonal
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p q n t s r u : ℕ}
  {U U' : Subgroup (V ≃ₗ[ℂ] V)} {G : Type} [Fintype G]

open Langlands Roots

namespace CShape
variable (x : CShape u G p q) (d : InC C p q)
  {z : (actual d x).line.Points} {w : CartanSp.Cross (Letters u) G} {k : (actual d x).stab}

theorem point_matrix (h : (actual d x).line.Returns z w k) :
    ∃ f, (x.parameter d z).Via (x.parameter d z) w f ∧ f ∈ C.compactGroup := by
  obtain ⟨f,hf,hk⟩ := x.compact_return d k
  exact ⟨f,(Marked.fixed_via _ (MonoidHom.id _) (x.point d) h f).mpr hf,hk⟩

theorem point_sign (h : (actual d x).line.Returns z w k)
    {f : V ≃ₗ[ℂ] V} (hf : (x.parameter d z).Via (x.parameter d z) w f)
    {g : Q.QC x.pairs x.s x.r} (hg : (x.parameter d z).Seen f g) :
    (actual d x).line.weight z w =
      (∏ j, Quaternionic.direction (reorder _ g.1) j) *
        CartanB.compactB (block finSumFinEquiv g.2) := by
  rw [Line.weight_fixed _ h,CartanQ.compact_C,← from_roots]
  exact x.return_sign d k ((Marked.fixed_via _ (MonoidHom.id _) (x.point d) h f).mp hf) hg

end CShape

namespace DShape
variable (x : DShape u G) (d : InD C (2*u+Fintype.card G))
  {z : (actual d x).line.Points} {w : Wreath.joint (Letters u) G} {k : (actual d x).stab}

theorem point_matrix (h : (actual d x).line.Returns z w k) :
    ∃ f, (x.parameter d z).Via (x.parameter d z) w.val f ∧ f ∈ C.compactGroup := by
  obtain ⟨f,hf,hk⟩ := x.compact_return d k
  exact ⟨f,(Marked.fixed_via _ (Wreath.joint _ _).subtype (x.point d) h f).mpr hf,hk⟩

theorem point_sign (h : (actual d x).line.Returns z w k)
    {f : V ≃ₗ[ℂ] V} (hf : (x.parameter d z).Via (x.parameter d z) w.val f)
    {g : Q.QD x.pairs x.k} (hg : (x.parameter d z).Seen f g) :
    (actual d x).line.weight z w =
      (∏ j, Quaternionic.direction (reorder _ g.1) j) * compactSign (permute g.2) := by
  rw [Line.weight_fixed _ h,CartanQ.compact_D,← from_roots]
  exact x.return_sign d k
    ((Marked.fixed_via _ (Wreath.joint _ _).subtype (x.point d) h f).mp hf) hg

end DShape

end BMSZ.Counting.CartanQ
