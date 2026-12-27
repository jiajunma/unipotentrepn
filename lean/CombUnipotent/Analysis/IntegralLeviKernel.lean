import CombUnipotent.Analysis.IntegralLeviProjection

/-! # Row determinants and the filtration of the unipotent kernel -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Graded
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}


open SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

open StringSpace OrthogonalFamily

open scoped Classical
variable {l : ℕ} {A : StringFamily C l} {k : Kind}

namespace Frame
variable {H : Frame A}

theorem row_proj (hg : g ∈ C.complexK) (u : Central C H.X g) (i : Fin l) (a : ℂ) :
    row C H.X g i.val a = gradeDet (A.M i).space (H.proj hg u i).val a := by
  have hs : Stable (H.proj hg u i).val ((A.M i).space.S.eigenspace a) := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff,(A.M i).space.mem_complexK.mp
      (H.proj hg u i).prop |>.2,Module.End.mem_eigenspace_iff.mp hv,map_smul]
  have h := detOn_exact (u.stable_end i.val a) (u.stable_end (i.val+1) a)
    (C.kernelEnd_succ_le H.X i.val a) (H.read i a) (H.read_surj i a)
    (fun v ↦ by rw [← mem_ker,H.read_ker];rfl) hs.auto.toLinearMap
    (fun v ↦ by
      obtain ⟨hx,_,hv⟩ := (C.mem_kernelEnd _ _ _ _).mp v.prop
      exact Subtype.ext (H.proj_end hg u i hx hv))
  change band C H.X g i.val a = band C H.X g (i.val+1) a * _ at h
  rw [row,gradeDet,h,mul_comm,mul_div_cancel_right₀ _ (u.band_ne _ _),hs.det]

omit [FiniteDimensional ℂ V]

theorem proj_mul {f : V ≃ₗ[ℂ] V} (hg : g ∈ C.complexK) (u : Central C H.X g)
    (hf : f ∈ C.complexK) (z : Central C H.X f) (w : Central C H.X (g * f)) :
    H.proj (C.complexK.mul_mem hg hf) w = H.proj hg u * H.proj hf z := by
  funext i
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [proj_apply,mul_apply_eq_comp,H.proj_end hg u i
    (by rw [z.commute,H.include_zero,map_zero]) ⟨_,by rw [z.power,H.include_pow]⟩]
  rfl

theorem radical_step (hg : g ∈ C.complexK) (u : Central C H.X g)
    (h : H.proj hg u = 1) {v : V} (hx : H.X v = 0)
    (i : Fin l) (hv : v ∈ range (H.X^i.val)) :
    g v - v ∈ range (H.X^(i.val+1)) := by
  obtain ⟨w,hw⟩ := hv
  have h' : g v ∈ range (H.X^i.val) := ⟨g w,(u.power _ _).trans (congrArg g hw)⟩
  apply (H.entry_zero (by rw [map_sub,u.commute,hx,map_zero,sub_zero]) i
    (Submodule.sub_mem _ h' ⟨w,hw⟩)).mp
  rw [map_sub,H.proj_end hg u i hx ⟨w,hw⟩,h]
  exact sub_self _

theorem radical_kills (hg : g ∈ C.complexK) (u : Central C H.X g)
    (h : H.proj hg u = 1) {v : V} (hx : H.X v = 0) :
    ((g.toLinearMap - 1)^l) v = 0 := by
  let N : Module.End ℂ V := g.toLinearMap - 1
  have hc (v : V) : H.X (N v) = N (H.X v) := by
    change H.X (g v - v) = g (H.X v) - H.X v
    rw [map_sub,u.commute]
  have ht : ∀ n ≤ l, (N^n) v ∈ range (H.X^n) := by
    intro n hn
    induction n with
    | zero => exact ⟨v,by simp⟩
    | succ n ih =>
      rw [pow_succ' N,mul_apply_eq_comp]
      have he := HalfFlag.intertwine_pow (f := H.X) (fun z ↦ (hc z).symm) n v
      rw [hx,map_zero] at he
      exact radical_step hg u h he.symm ⟨n,hn⟩ (ih (by omega))
  have h₀ := ht l le_rfl
  rw [H.power,range_zero] at h₀
  exact h₀

end Frame

end BMSZ.ClassicalSpace.PolarOrbit.Graded
