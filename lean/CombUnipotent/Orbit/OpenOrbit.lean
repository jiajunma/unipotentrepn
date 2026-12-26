import CombUnipotent.Orbit.EuclideanInertia

/-! # Open real orbits on a family of nilpotent elements -/

noncomputable section

namespace BMSZ.Orbit
open Module Filter Topology ClassicalSpace

variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {C : ClassicalSpace V} {D : ClassicalSpace W}
  {H : ClassicalSpace U} {T X Y : Module.End ℂ V} {S : Module.End ℂ W} {R : Module.End ℂ U}
  {A : Set (Module.End ℂ V)}

theorem Conjugate.trans {f : V ≃ₗ[ℂ] W} {g : W ≃ₗ[ℂ] U}
    (h : Conjugate C D T S f) (k : Conjugate D H S R g) :
    Conjugate C H T R (f.trans g) := by
  refine ⟨h.toPreserves.trans k.toPreserves,fun x ↦ ?_⟩
  rw [LinearEquiv.trans_apply,k.act,h.act,LinearEquiv.trans_apply]

def RealOrbit (C : ClassicalSpace V) (X Y : Module.End ℂ V) : Prop :=
  ∃ e, Conjugate C C X Y e

theorem RealOrbit.refl (C : ClassicalSpace V) (X : Module.End ℂ V) : RealOrbit C X X :=
  ⟨_,Preserves.refl C,fun _ ↦ rfl⟩

theorem RealOrbit.symm (h : RealOrbit C X Y) : RealOrbit C Y X :=
  let ⟨_,he⟩ := h
  ⟨_,he.symm⟩

theorem RealOrbit.trans (h : RealOrbit C X Y) (k : RealOrbit C Y T) : RealOrbit C X T :=
  let ⟨_,he⟩ := h
  let ⟨_,hf⟩ := k
  ⟨_,he.trans hf⟩

theorem RealOrbit.ranks (h : RealOrbit C X Y) (i : ℕ) : powerRank X i = powerRank Y i :=
  let ⟨_,he⟩ := h
  Jordan.ranks_of_similar he.act i

/-- The nonempty relatively open intersection of Definition A.1. -/
def OpenOrbit (C : ClassicalSpace V) (T : Module.End ℂ V) (A : Set (Module.End ℂ V)) : Prop :=
  {Y | Y ∈ A ∧ RealOrbit C T Y}.Nonempty ∧ Euclidean.OpenIn A {Y | Y ∈ A ∧ RealOrbit C T Y}

namespace Euclidean

variable [FiniteDimensional ℂ V]

/-- A witness of the same ranks in the real affine fibre through
each point suffices for density of all the rank lower bounds. -/
theorem dense_ranks (hx : IsNilpotent X)
    (hl : ∀ Y ∈ A, ∃ Z, (∀ i, powerRank X i ≤ powerRank Z i) ∧
      ∀ t : ℝ, Y + (t : ℂ) • (Z-Y) ∈ A) :
    DenseIn A {Y | Y ∈ A ∧ ∀ i, powerRank X i ≤ powerRank Y i} := by
  refine dense_of_lines (fun _ h ↦ h.1) ?_
  intro Y hy
  obtain ⟨Z,hz,ht⟩ := hl Y hy
  obtain ⟨f,hf,he,hr⟩ := Zariski.certificate hx hz
  have h := Zariski.line_finite (x := Y) (v := Z-Y) (z := 1) hf (by simp [he])
  refine ⟨Z-Y,(h.preimage (Set.injOn_of_injective Complex.ofReal_injective)).subset ?_⟩
  intro t hk
  by_contra h₀
  exact hk ⟨ht t,hr _ h₀⟩

theorem rank_upper (hy : Y ∈ A) (hn : IsNilpotent Y)
    (hd : DenseIn A {Z | Z ∈ A ∧ ∀ i, powerRank X i ≤ powerRank Z i})
    (hm : ∀ Z ∈ A, (∀ i, powerRank X i ≤ powerRank Z i) → ∀ i, powerRank X i = powerRank Z i)
    (i : ℕ) : powerRank Y i ≤ powerRank X i := by
  let := topology (Module.End ℂ V)
  obtain ⟨W,hw,ho,h⟩ := mem_nhds_iff.mp (ranks_near hn)
  obtain ⟨Z,hz,ha,hr⟩ := mem_closure_iff.mp (hd.2 hy) W ho h
  exact (hw hz i).trans_eq (hm Z ha hr i).symm

theorem open_orbit_iff
    (ha : ∀ Y ∈ A, RealElement C Y ∧ IsNilpotent Y)
    (hd : DenseIn A {Y | Y ∈ A ∧ ∀ i, powerRank X i ≤ powerRank Y i})
    (hm : ∀ Y ∈ A, (∀ i, powerRank X i ≤ powerRank Y i) → ∀ i, powerRank X i = powerRank Y i) :
    OpenOrbit C T A ↔ (∃ Y ∈ A, RealOrbit C T Y) ∧ ∀ i, powerRank X i = powerRank T i := by
  constructor
  · rintro ⟨hne,ho⟩
    obtain ⟨Y,⟨hy,hc⟩,_,hr⟩ := hd.meets ho hne
    exact ⟨hne,fun i ↦ (hm _ hy hr i).trans (hc.ranks i).symm⟩
  · rintro ⟨hne,hr⟩
    refine ⟨hne,openIn_of_near (fun _ h ↦ h.1) ?_⟩
    rintro Y ⟨hy,hc⟩
    have he (i) := (hr i).trans (hc.ranks i)
    have hn := ha Y hy
    filter_upwards [ranks_near hn.2,conjugate_near hn.1 hn.2] with Z hz hj hZ
    have hf := hm Z hZ fun i ↦ (he i).le.trans (hz i)
    exact ⟨hZ,hc.trans (hj (ha Z hZ).1 fun i ↦ (he i).symm.trans (hf i))⟩

end Euclidean
end BMSZ.Orbit
