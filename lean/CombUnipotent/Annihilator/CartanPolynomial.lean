import CombUnipotent.Annihilator.LatticePowers

/-! # The Weyl action in the first variable of (3.10) -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Right action on points of the Cartan by transpose. -/
def transpose (g : R.weyl) (x : B.h) : B.h :=
  (Module.evalEquiv ℂ B.h).symm (((Module.evalEquiv ℂ B.h) x).comp g.val.toLinearMap)

theorem transpose_eval (g : R.weyl) (x : B.h) (ν : B.Weight) :
    ν (R.transpose g x) = g.val ν x :=
  LinearMap.congr_fun ((Module.evalEquiv ℂ B.h).apply_symm_apply _) ν

theorem transpose_mul (g h : R.weyl) (x : B.h) :
    R.transpose (g*h) x = R.transpose h (R.transpose g x) := by
  apply (Module.evalEquiv ℂ B.h).injective
  apply LinearMap.ext
  intro ν
  change ν _ = ν _
  rw [R.transpose_eval,R.transpose_eval,R.transpose_eval]
  rfl

theorem transpose_one (x : B.h) : R.transpose 1 x = x := by
  apply (Module.evalEquiv ℂ B.h).injective
  exact LinearMap.ext fun ν ↦ R.transpose_eval 1 x ν

def onCartan : Representation ℂ R.weyl (B.h → ℂ) where
  toFun g :=
    { toFun := fun p ↦ p ∘ R.transpose g
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := LinearMap.ext fun p ↦ funext fun x ↦ congrArg p (R.transpose_one x)
  map_mul' g h := LinearMap.ext fun p ↦ funext fun x ↦ congrArg p (R.transpose_mul g h x)

theorem on_power (g : R.weyl) (ν : B.Weight) (d : ℕ) :
    R.onCartan g ((⇑ν : B.h → ℂ)^d) = (⇑(g.val ν) : B.h → ℂ)^d := by
  funext x
  exact congrArg (· ^ d) (R.transpose_eval g x ν)

theorem on_homogeneous (g : R.weyl) (d : ℕ) :
    ∀ p ∈ Powers.space (E := B.h) ⊤ d, R.onCartan g p ∈ Powers.space ⊤ d := by
  suffices Powers.space ⊤ d ≤ (Powers.space ⊤ d).comap (R.onCartan g) from
    fun _ hp ↦ this hp
  apply Submodule.span_le.mpr
  rintro _ ⟨ν,_,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,R.on_power]
  exact Powers.pure Submodule.mem_top _

/-- The ambient homogeneous polynomials used for fake degrees. -/
def symmetric (d : ℕ) :=
  R.onCartan.subrepresentation (Powers.space ⊤ d) (fun g ↦ R.on_homogeneous g d)

end BMSZ.Counting.Continuation.AV.Flag.Roots
