import CombUnipotent.Analysis.SphericalRootsGlobal

/-! # Obtaining the germ from a separating observable and a tangent frame -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Topology Filter

variable {R : Signature} {n : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Axis G R}

structure Observable (A : Axis G R) (o : Order R n) where
  u : Coord n → G
  cont : Continuous u
  zero : u 0 = 1
  scale : ∀ t x, (A.a t)⁻¹ * u x * A.a t = u (dilate (w o t) x)
  y : G → Coord n
  continuous : Continuous y
  sep : Set.InjOn y A.N
  frame : HasStrictFDerivAt (y ∘ u) ((ContinuousLinearEquiv.refl ℝ (Coord n)) :
    Coord n →L[ℝ] Coord n) 0
  pair : ∃ D : Coord n × Coord n →L[ℝ] Coord n,
    HasStrictFDerivAt (fun p : Coord n × Coord n ↦ y (u p.1 * u p.2)) D 0

namespace Observable
variable (F : Observable A o)

theorem mem (x : Coord n) : F.u x ∈ A.N := by
  change Tendsto (fun s ↦ A.flow s (F.u x)) atTop (𝓝 1)
  simp only [Axis.flow,F.scale]
  exact F.zero ▸ (F.cont.tendsto _).comp (shrink o x)

def back := F.frame.localInverse (F.y ∘ F.u) (ContinuousLinearEquiv.refl ℝ (Coord n)) 0

theorem local_inv : ∀ᶠ g in 𝓝 (1 : G), g ∈ A.N → F.u (F.back (F.y g)) = g := by
  have h := F.frame.eventually_right_inverse
  rw [Function.comp_apply,F.zero] at h
  filter_upwards [(F.continuous.tendsto 1).eventually h] with g hg
  intro hn
  exact F.sep (F.mem _) hn hg

theorem local_cont : ∀ᶠ g in 𝓝 (1 : G), ContinuousAt (F.back ∘ F.y) g := by
  let e := F.frame.toOpenPartialHomeomorph (F.y ∘ F.u)
  have he : F.y 1 ∈ e.target := by
    rw [← F.zero]
    exact e.map_source F.frame.mem_toOpenPartialHomeomorph_source
  filter_upwards [(F.continuous.tendsto 1).eventually
    (eventually_mem_set.mpr (e.open_target.mem_nhds he))] with g hg
  exact (e.continuousAt_symm hg).comp F.continuous.continuousAt

def germ : Germ A o where
  u := F.u
  cont := F.cont
  zero := F.zero
  scale := F.scale
  v := F.back ∘ F.y
  left := F.frame.eventually_left_inverse
  right := F.local_inv
  regular := F.local_cont
  diff := by
    obtain ⟨D,hD⟩ := F.pair
    have h := F.frame.to_localInverse
    rw [show (F.y ∘ F.u) 0 =
      (fun p : Coord n × Coord n ↦ F.y (F.u p.1 * F.u p.2)) 0 by
        simp only [Prod.fst_zero,Prod.snd_zero,Function.comp_apply,F.zero,mul_one]] at h
    exact ⟨_,h.comp (f := fun p : Coord n × Coord n ↦ F.y (F.u p.1 * F.u p.2)) 0 hD⟩

end Observable
end BMSZ.Analysis.Positive.ClassicalRoots
