import CombUnipotent.Symmetric.MarkedCoverSubgroup
import CombUnipotent.Symmetric.MarkedConjugate

/-! # Lifting the permutation to either signature group and computing its conjugation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Module Frame Standard Standard.UnitaryBlocks BMSZ.Orbit BMSZ.UnitaryFock Covariant
open Covariant.Signature

variable {n : ℕ} {g : GroupLabel} {s : Signs}
  {x y : Marked n} {σ : S n} {B C : Basis (Fin n) ℂ (V g)}

theorem sheet_transport_iff (hb : x.UnitaryFrame (signatureSpace g) B)
    (hc : y.UnitaryFrame (signatureSpace g) C) (σ : S n) :
    (∃ k : group g, Carries B C σ (Sheet.linear g k)) ↔ σ • hb.signed = hc.signed := by
  rw [← unitary_transport_iff hb hc]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨UnitaryBlocks.action g k, hk⟩
  · rintro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := action_onto g a
    subst a
    exact ⟨k, ha⟩

theorem Sheet.scalar_conjugate (k l : group g) :
    scalar g (k * l * k⁻¹) = scalar g l := by
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

theorem UnitaryFrame.plain_conjugate (hb : x.UnitaryFrame (signatureSpace g) B)
    (hc : y.UnitaryFrame (signatureSpace g) C) (h : g.1 = false)
    {k : group g} (hk : Carries B C σ (Sheet.linear g k)) (hp : x.Matches y σ)
    (z : x.torus true) :
    k * (hb.plainEquiv h z).val * k⁻¹ = (hc.plainEquiv h (hp.relabel true z)).val := by
  apply (action_plain h).1
  rw [map_mul, map_mul, map_inv]
  change UnitaryBlocks.action g k * (Sheet.forget B (hb.plainEquiv h z)).val *
    (UnitaryBlocks.action g k)⁻¹ = (Sheet.forget C (hc.plainEquiv h _)).val
  rw [hb.plain_action, hc.plain_action]
  exact hb.conjugate hc hk hp z

theorem UnitaryFrame.cover_conjugate
    {B C : Basis (Fin n) ℂ (V (true, s))}
    (hb : x.UnitaryFrame (signatureSpace (true, s)) B)
    (hc : y.UnitaryFrame (signatureSpace (true, s)) C)
    {k : group (true, s)} (hk : Carries B C σ (Sheet.linear (true, s) k))
    (hp : x.Matches y σ) (z : x.detCover) :
    k * (hb.coverEquiv z).val * k⁻¹ = (hc.coverEquiv (hp.relabelCover z)).val := by
  apply Sheet.ext
  · have he : UnitaryBlocks.action (true, s) (k * (hb.coverEquiv z).val * k⁻¹) =
        UnitaryBlocks.action (true, s) (hc.coverEquiv (hp.relabelCover z)).val := by
      rw [map_mul, map_mul, map_inv]
      change UnitaryBlocks.action (true, s) k * (Sheet.forget B (hb.coverEquiv z)).val *
        (UnitaryBlocks.action (true, s) k)⁻¹ = (Sheet.forget C (hc.coverEquiv _)).val
      rw [hb.cover_action, hc.cover_action, hp.relabel_project]
      exact hb.conjugate hc hk hp (Det.project x z)
    exact congrArg Subtype.val he
  · rw [Sheet.scalar_conjugate, hb.cover_phase, hc.cover_phase, hp.relabel_phase]

end BMSZ.Counting.Symmetric.Marked
