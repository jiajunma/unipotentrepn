import CombUnipotent.Cartans.PacketSourceReturn

/-! # Deriving the translation matrix from regular extremal weights -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit

open Module Representation Wall Finset
open RealTorus.Coherent (Coset)

section Regular

variable {G H L V : Type} [Group G] [Group H] [AddCommGroup L] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {A : Coset G L} {φ : H →* G}
  {W : Chart A ρ} {ν η : L} {X : Extremal W φ ν}

/-- Geometric conditions on the regular point μ = ν + η, independent of the
coherent representation and of weight multiplicities. -/
structure Nearest (X : Extremal W φ ν) (η : L) : Prop where
  regular (s : X.Weyl) : X.w s (X.point (ν + η)) = X.point (ν + η) → ∀ z, X.w s z = z
  close (s : X.Weyl) : ‖X.w s (X.point (ν + η)) - X.point ν‖ ≤ ‖X.j η‖ →
    X.w s (X.point ν) = X.point ν

theorem nearest (X : Extremal W φ ν) : ∃ η, Nearest X η := by
  obtain ⟨y,d,hd,hy⟩ := X.rational
  obtain ⟨η,hr,hs⟩ := distant X.j X.w X.faithful _ y d hd hy
  refine ⟨η,?_⟩
  constructor <;> intro s <;> rw [X.add]
  · exact hr s
  · exact hs s

/-- Classical facts on the Weyl action and the extreme weights, before
projection to any infinitesimal character. -/
structure Extremes (X : Extremal W φ ν) : Prop where
  action (h : H) : ∃ s, ∀ ξ, X.point (A.act (φ h)⁻¹ ξ) = X.w s (X.point ξ)
  faithful (h : H) : (∀ ξ, A.act (φ h)⁻¹ ξ = ξ) → h = 1
  fixes (h : H) : A.act (φ h)⁻¹ ν = ν
  one (η β : L) (s) : X.j β = X.w s (X.j η) →
    (W.equations.weights (X.rep η)).count β = 1

/-- The weights which can return to the regular block. -/
def difference (A : Coset G L) (φ : H →* G) (ν η : L) (h : (⊤ : Subgroup H)) :=
  A.act (φ h.val)⁻¹ (ν + η) - ν

theorem add_difference (A : Coset G L) (φ : H →* G) (ν η : L) (h : (⊤ : Subgroup H)) :
    ν + difference A φ ν η h = A.act (φ h.val)⁻¹ (ν + η) :=
  add_sub_cancel _ _

namespace Extremes

variable (T : Extremes X) (N : Nearest X η)

include T N in
theorem inj : Function.Injective (difference A φ ν η) := by
  intro h k he
  have hfix : A.act (φ (h.val * k.val⁻¹))⁻¹ (ν + η) = ν + η := by
    have hh := congrArg (ν + ·) he
    rw [add_difference,add_difference] at hh
    rw [map_mul,map_inv,mul_inv_rev,inv_inv,A.mul,hh,← A.mul,mul_inv_cancel,A.one]
  obtain ⟨s,hs⟩ := T.action (h.val * k.val⁻¹)
  have hr := N.regular s ((hs _).symm.trans (congrArg X.point hfix))
  exact Subtype.ext (mul_inv_eq_one.mp (T.faithful _ fun ξ ↦ X.inj ((hs ξ).trans (hr _))))

include T in
theorem multiplicity (η : L) (h : (⊤ : Subgroup H)) :
    (W.equations.weights (X.rep η)).count (difference A φ ν η h) = 1 := by
  obtain ⟨s,hs⟩ := T.action h.val
  have hf := hs ν
  rw [T.fixes] at hf
  have he := hs (ν + η)
  rw [← add_difference,X.add,X.add,map_add,← hf] at he
  exact T.one _ _ s (add_left_cancel he)

include N in
theorem outside {β : L} (hb : β ∈ W.equations.weights (X.rep η))
    (ho : β ∉ Set.range (difference A φ ν η)) (x : V) :
    X.project (ν + η) (W.value (ν + β) x) = 0 := by
  refine X.kills _ _ ?_ _ ((W.equiv x).property.1 _)
  rintro ⟨s,hs⟩
  obtain ⟨g,hg⟩ := X.fixes s (N.close s (by
    rw [hs,X.add,add_sub_cancel_left]
    exact X.bound _ hb))
  apply ho
  refine ⟨⟨g,Subgroup.mem_top _⟩,add_left_cancel (a := ν) ?_⟩
  rw [add_difference]
  exact X.inj ((hg _).trans hs)

variable [Finite H]

include T N in
/-- Starkly different inputs enter on the two sides. The left side uses
tensoring and central projection. The right side uses the group action. -/
theorem projection (x : V) :
    X.project (ν + η) (W.equations.tensor (X.rep η) (W.value ν x)) =
      W.value (ν + η) (reynolds ρ φ x) := by
  let := Fintype.ofFinite (⊤ : Subgroup H)
  let f := difference A φ ν η
  let w := W.equations.weights (X.rep η)
  have sub : univ.image f ⊆ w.toFinset := by
    intro β hb
    obtain ⟨h,_,rfl⟩ := mem_image.mp hb
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      (show 0 < w.count (f h) from (T.multiplicity η h).symm ▸ Nat.one_pos))
  rw [W.recursion,map_multiset_sum,Multiset.map_map,sum_multiset_map_count,
    ← sum_subset sub,reynolds,par_apply,map_sum,sum_image (T.inj N).injOn]
  · refine sum_congr rfl fun h _ ↦ ?_
    change w.count (f h) • X.project (ν + η) (W.value (ν + f h) x) = _
    rw [show w.count (f h) = 1 from T.multiplicity η h,one_smul,
      show ν + f h = _ from add_difference A φ ν η h,MonoidHom.comp_apply,← W.action]
    exact X.keeps _ _ ((W.equiv _).property.1 _)
  · intro β hb hn
    have ho : β ∉ Set.range f := by
      rintro ⟨h,rfl⟩
      exact hn (mem_image_of_mem f (mem_univ h))
    change _ • X.project (ν + η) (W.value (ν + β) x) = 0
    rw [outside N (Multiset.mem_toFinset.mp hb) ho,smul_zero]

include T N in
/-- For a composition series, it suffices to identify its actual class
in the Grothendieck group. Injectivity at a regular point removes the
evaluation map. -/
theorem formula {I : Type} (b : Basis I ℂ V) (k : I) (factors : List I)
    (h : X.project (ν + η) (W.equations.tensor (X.rep η) (W.value ν (b k))) =
      (factors.map (fun i ↦ W.value (ν + η) (b i))).sum) :
    reynolds ρ φ (b k) = (factors.map b).sum := by
  apply W.injective (X.regular _ N.regular)
  rw [← T.projection N,h,map_list_sum,List.map_map]
  rfl

end Extremes

end Regular

end BMSZ.Theory.Packet.Source
