import CombUnipotent.Theory.WavefrontOriginCharts

/-! # Comparing two lifts whose inducing spaces can differ -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen Analysis.StarExact
attribute [local instance] Two.model_poly Analysis.CompletedTensor.polynormable
  Analysis.QuotientDual.polynormable_quotient

variable {S A : Stage} {D : LocalData} {L : Stages}
  {X Y : Smooth A} {x : ℕ} {xs : DualPart}
open Analysis (CompletedTensor Model pureTensor)
open Analysis.Heisenberg Analysis.RootDensity Analysis.SectionTen.Moment
open GoodTower

variable {t : Theta S X x} {v : Theta S Y x} {p : Paint (x :: xs)}

def Equivalent (X Y : Smooth A) : Prop :=
  ∃ f : X.E ≃L[ℂ] Y.E, ∀ g x, f (X.π g x) = Y.π g (f x)

theorem Equivalent.refl (X : Smooth A) : Equivalent X X :=
  ⟨ContinuousLinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩

theorem Equivalent.symm (h : Equivalent X Y) : Equivalent Y X := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.symm,fun g x ↦ ?_⟩
  apply e.injective
  rw [e.apply_symm_apply,he,e.apply_symm_apply]

theorem Equivalent.trans {Z : Smooth A} (h : Equivalent X Y) (h' : Equivalent Y Z) :
    Equivalent X Z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := h'
  exact ⟨e.trans f,fun g x ↦ (congrArg f (he g x)).trans (hf g (e x))⟩

/-- Only the oscillator normalization is being compared here. -/
def SameOscillator (t : Theta S X x) (v : Theta S Y x)
    (i : Model t.l ≃L[ℂ] Model v.l) : Prop :=
  ∀ g h y, i ((t.Ω.atPoint (g,h)).op y) = (v.Ω.atPoint (g,h)).op (i y)

theorem common_oscillator {T : Tower} {C : Charts T} {W : Tensors T}
    {s z w} {a : Position C S s z} {b : Position C A s.dual w}
    (r : W.Realization a b t.Ω) (r' : W.Realization a b v.Ω) :
    ∃ i, SameOscillator t v i := by
  obtain ⟨i,hi⟩ := r
  obtain ⟨j,hj⟩ := r'
  refine ⟨i.trans j.symm,fun g h y ↦ ?_⟩
  apply j.injective
  rw [ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.trans_apply,j.apply_symm_apply,
    hj,j.apply_symm_apply,hi]

theorem same_signs (h : t.Characters p) (h' : v.Characters p) :
    t.before.val = v.before.val ∧ t.after.val = v.after.val := by
  constructor
  · cases e : p.before
    · rw [h.before_one e,h'.before_one e]
    exact MonoidHom.ext fun g ↦ (h.before_det e g).trans (h'.before_det e g).symm
  cases e : p.after
  · rw [h.after_one e,h'.after_one e]
  have ho := from_compact (A := S.toClassicalGroup) false (t.after.val * v.after.val)
    (fun k ↦ by rw [MonoidHom.mul_apply,h.after_det e k,← h'.after_det e k,v.after_sq]; rfl)
  apply MonoidHom.ext
  intro g
  have hn : v.after.val g ≠ 0 := isUnit_iff_ne_zero.mp ((Group.isUnit g).map v.after.val)
  have hk : t.after.val g * v.after.val g = 1 := DFunLike.congr_fun ho g
  exact mul_right_cancel₀ hn (hk.trans (v.after_sq g).symm)

end BMSZ.Theory.WavefrontRow
