import CombUnipotent.Howe.Compression

/-!
# Real Howe duality when the oscillator is a line

Either member may have zero defining space. Kernel signs on a cover are
retained. We only use the action on the line, so it can carry a nontrivial
character on either side.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant

namespace Scalar

variable {G : Type} [Group G] {X Y : Action G}

theorem generated (sx : X.Simple) (hs : ∀ g x, ∃ c : ℂ, X.act g x = c • x)
    {x : X.V} (hx : x ≠ 0) (z : X.V) : ∃ c : ℂ, c • x = z := by
  let S := Submodule.span ℂ {x}
  have ht := sx.2 S S.isClosed_of_finiteDimensional (fun g y hy ↦ by
    obtain ⟨c, hc⟩ := hs g y
    rw [hc]
    exact S.smul_mem _ hy)
  have hS : S = ⊤ := ht.resolve_left fun h ↦ hx
    (show x ∈ (⊥ : Submodule ℂ X.V) from h ▸ (show x ∈ S from
      Submodule.mem_span_singleton_self x))
  exact Submodule.mem_span_singleton.mp (show z ∈ S from hS.symm ▸ Submodule.mem_top)

theorem equiv (sx : X.Simple) (hs : ∀ g x, ∃ c : ℂ, X.act g x = c • x) :
    Nonempty (ℂ ≃L[ℂ] X.V) := by
  have := sx.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X.V)
  let u := LinearMap.toSpanSingleton ℂ X.V x
  have hu : Function.Bijective u := ⟨smul_left_injective ℂ hx, generated sx hs hx⟩
  exact ⟨(LinearEquiv.ofBijective u hu).toContinuousLinearEquiv⟩

theorem iso (sx : X.Simple) (sy : Y.Simple)
    (hs : ∀ g, ∃ c : ℂ, (∀ x, X.act g x = c • x) ∧ ∀ y, Y.act g y = c • y) :
    Isomorphic X Y := by
  obtain ⟨u⟩ := equiv sx (fun g x ↦ (hs g).elim fun c h ↦ ⟨c, h.1 x⟩)
  obtain ⟨v⟩ := equiv sy (fun g y ↦ (hs g).elim fun c h ↦ ⟨c, h.2 y⟩)
  refine ⟨u.symm.trans v, fun g x ↦ ?_⟩
  obtain ⟨c, hc, hd⟩ := hs g
  rw [hc, hd, map_smul]

end Scalar

namespace Pair
variable {P : Pair} {X : Action P.source.G} {Y : Action P.target.G}
  {v : P.W.V} (hv : ∀ w : P.W.V, ∃ c : ℂ, w = c • v)

namespace Joint
variable (b : P.Joint X Y) (hb : b.Nonzero)
include hv hb

theorem source_scalar (sx : X.Simple) {h c}
    (hc : P.W.act (1, h⁻¹) v = (c : ℂ) • v) (x : X.V) : X.act h x = c • x := by
  apply sub_eq_zero.mp
  apply b.separates hb sx
  intro w
  obtain ⟨d, rfl⟩ := hv w
  have he : b.B (X.act h x) v = c • b.B x v := by
    simpa only [hc, map_smul, inv_inv] using (b.source_act h⁻¹ x v).symm
  simp only [map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, he, sub_self, smul_zero]

theorem target_scalar (sy : Y.Simple) {g c}
    (hc : P.W.act (g, 1) v = (c : ℂ) • v) (y : Y.V) : Y.act g y = c • y := by
  let E := (Y.act g).eqLocus (c • LinearMap.id)
  have he : IsClosed (E : Set Y.V) := isClosed_eq (Y.cont g) (continuous_const.smul continuous_id)
  have ht : E = ⊤ := by
    apply b.spans hb sy he
    intro x w
    obtain ⟨d, rfl⟩ := hv w
    change Y.act g (b.B x (d • v)) = c • b.B x (d • v)
    rw [← b.target_act, map_smul, hc, map_smul, map_smul, smul_comm, map_smul]
  exact show y ∈ E from ht.symm ▸ Submodule.mem_top

end Joint

include hv in
/-- Strong Howe duality for arbitrary coefficient categories and an
oscillator spanned by one vector. All conclusions concern actual actions. -/
theorem howe_of_line : P.Howe where
  target := by
    rintro X Y Z ⟨_, _, _, sy, b, hb⟩ ⟨_, _, _, sz, a, ha⟩
    apply Scalar.iso sy sz
    intro g
    obtain ⟨c, hc⟩ := hv (P.W.act (g, 1) v)
    exact ⟨c, b.target_scalar hv hb sy hc, a.target_scalar hv ha sz hc⟩
  source := by
    rintro X U Y ⟨_, sx, _, _, b, hb⟩ ⟨_, su, _, _, a, ha⟩
    apply Scalar.iso sx su
    intro h
    obtain ⟨c, hc⟩ := hv (P.W.act (1, h⁻¹) v)
    exact ⟨c, b.source_scalar hv hb sx hc, a.source_scalar hv ha su hc⟩
  multiplicity := by
    intro X Y _ sx _ sy b a hb
    have hx (h x) : ∃ c : ℂ, X.act h x = c • x := by
      obtain ⟨c, hc⟩ := hv (P.W.act (1, h⁻¹) v)
      exact ⟨c, b.source_scalar hv hb sx hc x⟩
    have hy (g y) : ∃ c : ℂ, Y.act g y = c • y := by
      obtain ⟨c, hc⟩ := hv (P.W.act (g, 1) v)
      exact ⟨c, b.target_scalar hv hb sy hc y⟩
    obtain ⟨x, w, h⟩ := hb
    obtain ⟨d, rfl⟩ := hv w
    have hn : b.B x v ≠ 0 := fun e ↦ h (by rw [map_smul, e, smul_zero])
    have hn' : x ≠ 0 := fun e ↦ hn (by rw [e, map_zero]; rfl)
    obtain ⟨c, hc⟩ := Scalar.generated sy hy hn (a.B x v)
    refine ⟨c, fun z t ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Scalar.generated sx hx hn' z
    obtain ⟨l, rfl⟩ := hv t
    simp only [map_smul, LinearMap.smul_apply, ← hc]
    rw [smul_comm c l, smul_comm c k]

end Pair
end BMSZ.Theory.GoodCoinvariant
