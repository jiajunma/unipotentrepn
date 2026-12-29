import CombUnipotent.Howe.Compression

/-!
# Multiplicity one from the two cyclic actions

For two joint maps use the first degree on which at least one of them is
nonzero. At a surviving compact column the two evaluations have the same
image and the same kernel. A singular linear combination vanishes globally
by source simplicity. This treats repeated isomorphic quotients.
-/

noncomputable section
namespace BMSZ.Theory.GoodCoinvariant.Pair

open BMSZ.Howe

variable {P : Pair} {X U : Action P.source.G} {Y Z : Action P.target.G}
  {N : Submodule ℂ P.W.V} {C : P.Column N}

namespace Joint
variable (b : P.Joint X Y)

/-- Difference of two joint maps, in the coinvariant convention. -/
def subMul (a : P.Joint X Y) (c : ℂ) : P.Joint X Y where
  B := b.B - c • a.B
  continuous := b.continuous.sub (continuous_const.smul a.continuous)
  equivariant g h x w := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, b.equivariant, a.equivariant,
      map_sub, map_smul]

/-- For a common source, nonzero evaluation on the first column for one
map forces nonzero evaluation for every other surviving map. -/
theorem same_source (a : P.Joint X Z) (hx : C.OnSource X)
    (ha : a.Nonzero) (sx : X.Simple) (hna : a.Kills N) {x}
    (h : b.B x C.v ≠ 0) : a.B x C.v ≠ 0 := by
  obtain ⟨e, _, he⟩ := hx
  intro h₀
  have hz := (a.detects_source (C := C) ha sx hna (a.transfer_source he) x).mp h₀
  apply h
  rw [← C.left, ← b.transfer_source he, hz, map_zero]
  rfl

theorem column_range (hb : b.Nonzero) (sy : Y.Simple) (hn : b.Kills N)
    (hx : C.OnSource X) {r : Y.V →L[ℂ] Y.V}
    (hr : ∀ y w, (r y, C.q w) ∈ orbitSpan fun g ↦ (Y.act g y, P.W.act (g, 1) w)) :
    LinearMap.range r.toLinearMap = LinearMap.range (b.atVector C.v) := by
  obtain ⟨e, hf, he⟩ := hx
  exact b.target_range (C := C) hb sy hn (b.transfer_target hr)
    (b.finite_column (C := C) hf (b.transfer_source he))

/-- For a common target the two images are exactly the same subspace. -/
theorem same_target (a : P.Joint U Y) (hx : C.OnSource X) (hu : C.OnSource U)
    (hy : C.OnTarget Y) (hb : b.Nonzero) (ha : a.Nonzero) (sy : Y.Simple)
    (hnb : b.Kills N) (hna : a.Kills N) :
    LinearMap.range (b.atVector C.v) = LinearMap.range (a.atVector C.v) := by
  obtain ⟨r, hr⟩ := hy
  exact (b.column_range hb sy hnb hx hr).symm.trans (a.column_range ha sy hna hu hr)

end Joint

/-- The smooth multiplicity assertion for the original jointly continuous
bilinear maps. No closure theorem for the full theta lift is used here. -/
theorem DegreeSpaces.multiplicity (D : P.DegreeSpaces) (hx : X ∈ P.source.cw)
    (sx : X.Simple) (hy : Y ∈ P.target.cw) (sy : Y.Simple) (b a : P.Joint X Y)
    (hb : b.Nonzero) : ∃ c : ℂ, ∀ x w, a.B x w = c • b.B x w := by
  classical
  by_cases ha : a.Nonzero
  · obtain ⟨d, C, hc, hnb, hna, h⟩ := b.first D hb a
    have ex := hc.1 X hx
    have hy' := hc.2 Y hy
    have h₀ : ∃ x, b.atVector C.v x ≠ 0 := by
      rcases h with ⟨x, he⟩ | ⟨x, he⟩
      · exact ⟨x, he⟩
      exact ⟨x, a.same_source b ex hb sx hnb he⟩
    have hr := a.same_target b ex ex hy' ha hb sy hna hnb
    obtain ⟨e, hf, he⟩ := ex
    have hfin := b.finite_column (C := C) hf (b.transfer_source he)
    obtain ⟨c, x, hn, heq⟩ := singular_combination _ _ hfin h₀ hr.le
    refine ⟨c, fun u w ↦ ?_⟩
    by_contra hne
    let f := a.subMul b c
    have hnf : f.Nonzero := ⟨u, w, sub_ne_zero.mpr hne⟩
    have hfN : f.Kills (P.lower D.piece d) := by
      intro z v hv
      change a.B z v - c • b.B z v = 0
      rw [show a.B z v = 0 from hna z hv, show b.B z v = 0 from hnb z hv, smul_zero, sub_zero]
    exact b.same_source f ⟨e, hf, he⟩ hnf sx hfN (x := x) hn (sub_eq_zero.mpr heq)
  exact ⟨0, fun x w ↦ (Classical.byContradiction fun h ↦ ha ⟨x, w, h⟩).trans
    (zero_smul ℂ (b.B x w)).symm⟩

end BMSZ.Theory.GoodCoinvariant.Pair
