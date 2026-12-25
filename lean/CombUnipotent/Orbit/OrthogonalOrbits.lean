import CombUnipotent.Orbit.CentralizerSigns
import CombUnipotent.Orbit.QuaternionicDeterminant

/-! # Restricting from the full isometry group to the special group -/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace HalfFlag SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {T S : Module.End ℂ V} {xs : DualPart}

/-- Real conjugacy with the determinant restriction for the special
orthogonal group. This uses all real points of SO. -/
def RealSpecial (C : ClassicalSpace V) (T S : Module.End ℂ V) : Prop :=
  ∃ f ∈ C.realGroup, (C.ε = 1 → LinearMap.det f.toLinearMap = 1) ∧ ∀ x, S (f x) = f (T x)

theorem RealSpecial.complex (h : RealSpecial C T S) : SpecialOrbit C T S := by
  obtain ⟨f,hf,hd,hs⟩ := h
  exact ⟨f,hf.1,hd,hs⟩

variable [FiniteDimensional ℂ V]

theorem positive_intertwiner {G : Subgroup (V ≃ₗ[ℂ] V)} (hg : G ≤ C.isometryGroup)
    {f g : V ≃ₗ[ℂ] V} (hf : f ∈ G) (hi : ∀ x, S (f x) = f (T x))
    (hk : g ∈ G) (hd : LinearMap.det g.toLinearMap = -1) (hc : ∀ x, T (g x) = g (T x)) :
    ∃ u ∈ G, LinearMap.det u.toLinearMap = 1 ∧ ∀ x, S (u x) = u (T x) := by
  rcases det_isometry (hg hf) with h|h
  · exact ⟨f,hf,h,hi⟩
  refine ⟨f*g,G.mul_mem hf hk,(det_comp f.toLinearMap g.toLinearMap).trans ?_,fun x ↦ ?_⟩
  · simp [h,hd]
  · change S (f (g x)) = f (g (T x))
    rw [hi,hc]

/-- An odd row rules out splitting over the complex numbers. -/
theorem special_of_odd (ht : T ∈ C.g) (hu : S ∈ C.g) (hc : HasColumns T xs)
    (hn : ¬EvenRows xs) : SpecialOrbit C T S ↔ HasColumns S xs := by
  refine ⟨fun h ↦ h.columns hc,fun h ↦ ?_⟩
  obtain ⟨f,hf,hi⟩ := (nilpotent_isometry rfl ht hu hc).mpr h
  by_cases he : C.ε = 1
  · obtain ⟨g,hg,hd,hk⟩ := (complex_centralizer_negative he ht hc).mpr hn
    obtain ⟨u,hu,hd,ht⟩ :=
      positive_intertwiner (C := C) (G := C.isometryGroup) le_rfl (f := f) hf hi hg hd hk
    exact ⟨u,hu,fun _ ↦ hd,ht⟩
  exact ⟨f,hf,fun he' ↦ (he he').elim,hi⟩

theorem EvenRows.det_of_special (h : EvenRows xs) (hc : HasColumns T xs)
    (ht : T ∈ C.g) (he : C.ε = 1) (hs : SpecialOrbit C T S)
    {f : V ≃ₗ[ℂ] V} (hf : f ∈ C.isometryGroup) (hi : ∀ x, S (f x) = f (T x)) :
    LinearMap.det f.toLinearMap = 1 := by
  obtain ⟨_,hx,hb⟩ := h.doubled hc
  have hm : FlagMove C.isometryGroup (space T) (space S) (LinearMap.det f.toLinearMap) :=
    ⟨f,hf,rfl,equivariant hi⟩
  exact hm.unique ((SpecialMove.orthogonal he).mp hs.space) (null ht) (dim_half hb hx)

/-- Imposing the complex branch on top of full real conjugacy is
necessary and sufficient. The quaternionic case uses positivity of
the determinant, even when there are odd rows. -/
theorem real_special_iff (ht : RealElement C T) (hc : HasColumns T xs) :
    RealSpecial C T S ↔ (∃ f ∈ C.realGroup, ∀ x, S (f x) = f (T x)) ∧ SpecialOrbit C T S := by
  constructor
  · intro h
    refine ⟨?_,h.complex⟩
    obtain ⟨f,hf,_,hi⟩ := h
    exact ⟨f,hf,hi⟩
  rintro ⟨⟨f,hf,hi⟩,hs⟩
  by_cases he : C.ε = 1
  · rcases C.d_cases with hd|hd
    · by_cases hx : EvenRows xs
      · exact ⟨f,hf,fun _ ↦ hx.det_of_special hc ht.skew he hs hf.1 hi,hi⟩
      obtain ⟨g,hg,hg'⟩ := (real_centralizer_negative he hd ht hc).mpr hx
      obtain ⟨u,hu,hu',hu''⟩ := positive_intertwiner (C := C) (G := C.realGroup)
        inf_le_left hf hi hg.1 hg' hg.2
      exact ⟨u,hu,fun _ ↦ hu',hu''⟩
    exact ⟨f,hf,fun _ ↦ det_quaternionic (C := C) (by rw [he,hd,one_mul]) hf,hi⟩
  exact ⟨f,hf,fun he' ↦ (he he').elim,hi⟩

theorem special_classes (ht : RealElement C T) (hc : HasColumns T xs)
    (hu : RealElement C S) (hs : HasColumns S xs) :
    RealSpecial C T S ↔ point (ht.read xs.length) = point (hu.read xs.length) ∧
      SpecialOrbit C T S := by
  rw [real_special_iff ht hc,real_orbit_iff ht hu hc.kill hs.kill]

end BMSZ.Orbit
