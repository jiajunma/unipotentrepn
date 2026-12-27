import CombUnipotent.Analysis.IntegralFockLevel

/-! # Principal quadratic creation terms make the image filtration a module filtration -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*} [Algebra (Poly W) (Pol ι)] {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}

structure Raising (F : Layers V X) (q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y) (W : Type*)
    [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)] where
  moment : MomentAction W ι
  act : Coordinate W → Module.End ℂ Y
  top : ∀ (a : Coordinate W) d (p : Slot ι d) m (x : F.space m),
    act a (q p.val x.val) - q (MvPolynomial.X (R := ℂ) a • p.val) x.val ∈ level F q (d/2+m)

def raiseSlot {d : ℕ} (h : MomentAction W ι) (a : Coordinate W) (p : Slot ι d) : Slot ι (d+2) :=
  ⟨MvPolynomial.X (R := ℂ) a • p.val,(MvPolynomial.mem_homogeneousSubmodule _ _).mpr
    (h.shift a ((MvPolynomial.mem_homogeneousSubmodule _ _).mp p.property))⟩

namespace Raising
variable (B : Raising F q W)

theorem step (a : Coordinate W) (n : ℕ) (y : Y) (hy : y ∈ level F q n) :
    B.act a y ∈ level F q (n+1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,m,p,x,h,rfl⟩ := hy
    have h₁ := mono F q (show d/2+m ≤ n+1 by omega) (B.top a d p m x)
    have h₂ := slot_mem F q (raiseSlot B.moment a p) x (show (d+2)/2+m ≤ n+1 by omega)
    exact (Submodule.sub_mem_iff_left _ h₂).mp h₁
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem twice (a b : Coordinate W) (n d m : ℕ) (p : Slot ι d) (x : F.space m)
    (h : d/2+m ≤ n) :
    B.act a (B.act b (q p.val x.val)) -
      q (MvPolynomial.X (R := ℂ) a • MvPolynomial.X (R := ℂ) b • p.val) x.val ∈
        level F q (n+1) := by
  have h₁ := B.step a n _ (mono F q h (B.top b d p m x))
  rw [map_sub] at h₁
  have h₂ := mono F q (show (d+2)/2+m ≤ n+1 by omega)
    (B.top a _ (raiseSlot B.moment b p) m x)
  change B.act a (q (MvPolynomial.X (R := ℂ) b • p.val) x.val) - _ ∈ level F q (n+1) at h₂
  simpa only [sub_add_sub_cancel,raiseSlot] using Submodule.add_mem _ h₁ h₂

theorem bracket (a b : Coordinate W) (n : ℕ) (y : Y) (hy : y ∈ level F q n) :
    B.act a (B.act b y) - B.act b (B.act a y) ∈ level F q (n+1) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,m,p,x,h,rfl⟩ := hy
    have h₁ := B.twice a b n d m p x h
    have h₂ := B.twice b a n d m p x h
    rw [smul_comm] at h₂
    simpa only [sub_sub_sub_cancel_right] using Submodule.sub_mem _ h₁ h₂
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx => simp only [map_smul,← smul_sub]; exact Submodule.smul_mem _ c hx

def layers : Layers W Y where
  space := level F q
  start := Fock.start F q
  mono := Fock.mono F q
  act := B.act
  step := B.step
  bracket := B.bracket

end Raising
end BMSZ.Analysis.SectionTen.Moment.Fock
