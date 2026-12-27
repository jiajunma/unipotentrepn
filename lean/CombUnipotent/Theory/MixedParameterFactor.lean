import CombUnipotent.Theory.MixedParameterTopology
import CombUnipotent.Orbit.FlagConjugacy

/-! # The real isotropic stabilizer times the native compact group -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Flag
open Topology MeasureTheory
variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {S : Stage}
  (u : Position C S s z)

open ClassicalSpace Module

theorem mem_compact (g : Domain u) :
    g ∈ compactGroup u ↔ (projection u g).val ∈ S.space.compactGroup := by
  change g ∈ S.native.K.map (chart u).toMonoidHom ↔ (chart u).symm g ∈ S.native.K
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ((chart u).symm_apply_apply x).symm ▸ hx
  · exact fun h ↦ ⟨_,h,(chart u).apply_symm_apply g⟩

variable {P : Submodule ℂ S.V} (hp : Isotropic S.space P)

include hp in
theorem factor (g : Domain u) :
    ∃ (q : groupQ u P) (k : compactGroup u), q.val * k.val = g := by
  let a := projection u g
  let R := P.map a.val.symm.toLinearMap
  have ha : Preserves S.space S.space a.val := ⟨rfl,rfl,a.property.1,a.property.2⟩
  have hr : Isotropic S.space R := ha.symm.map hp
  have hd : finrank ℂ R = finrank ℂ P :=
    a.val.symm.finrank_map_eq P
  obtain ⟨h,hk,he⟩ := hr.compact_transitive hp hd
  obtain ⟨k,hk'⟩ := projection_onto u ⟨h,hk.1⟩
  have hm : k ∈ compactGroup u := (mem_compact u k).mpr (by rw [hk']; exact hk)
  have eq (x : S.V) : a.val x ∈ P ↔ x ∈ R := by
    constructor
    · exact fun t ↦ ⟨_,t,a.val.symm_apply_apply x⟩
    · rintro ⟨y,hy,rfl⟩
      exact (a.val.apply_symm_apply y).symm ▸ hy
  have eh (x : S.V) : h x ∈ P ↔ x ∈ R := by
    rw [← he]
    exact ⟨fun ⟨_,hy,ey⟩ ↦ h.injective ey ▸ hy,fun hx ↦ ⟨x,hx,rfl⟩⟩
  let l : Domain u := k
  let x : T.G s z := g
  have hq : g * l⁻¹ ∈ groupQ u P := by
    change x * k⁻¹ ∈ parabolic u P
    rw [mem,map_mul,map_inv,hk']
    intro x
    change a.val (h.symm x) ∈ P ↔ _
    rw [eq,← eh,h.apply_symm_apply]
  exact ⟨⟨_,hq⟩,⟨l,hm⟩,inv_mul_cancel_right _ _⟩

end Flag

end BMSZ.Theory.MixedParameter
