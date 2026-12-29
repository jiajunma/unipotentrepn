import CombUnipotent.Analysis.NativeRallisDilationLift
import CombUnipotent.Analysis.OpenCellCompactExtensionLine

/-! # A finite set of compact directions and its iterated derivatives -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  {S : Subgroup K} {χ : S → ℂ} {D : Finset (ℝ → K)}
  {m : ℕ} {f g : C(K,ℂ)} {d : ℝ → K} {a b : ℝ}

def Covariant (χ : S → ℂ) (f : C(K,ℂ)) : Prop :=
  ∀ s : S, ∀ k, f (s.val*k) = χ s * f k

def Derivative (d : ℝ → K) (f g : C(K,ℂ)) : Prop :=
  ∀ k, HasDerivAt (fun t ↦ f (k*d t)) (g k) 0

def Bound (χ : S → ℂ) (D : Finset (ℝ → K)) : ℕ → C(K,ℂ) → ℝ → Prop
  | 0, f, a => Covariant χ f ∧ ‖f‖ ≤ a
  | n+1, f, a => (Covariant χ f ∧ ‖f‖ ≤ a) ∧
      ∀ d ∈ D, ∃ g, Bound χ D n g a ∧ Derivative d f g

theorem Bound.zero (h : Bound χ D m f a) : Covariant χ f ∧ ‖f‖ ≤ a := by
  cases m
  · exact h
  exact h.1

theorem Bound.one (h : Bound χ D (m+1) f a) : Bound χ D 1 f a := by
  refine ⟨h.1,fun e he ↦ ?_⟩
  obtain ⟨v,hv,hd⟩ := h.2 e he
  exact ⟨v,hv.zero,hd⟩

theorem Bound.mono (h : Bound χ D m f a) (hab : a ≤ b) : Bound χ D m f b := by
  induction m generalizing f with
  | zero => exact ⟨h.zero.1,h.zero.2.trans hab⟩
  | succ m ih =>
    refine ⟨⟨h.zero.1,h.zero.2.trans hab⟩,fun d hd ↦ ?_⟩
    obtain ⟨v,hv,he⟩ := h.2 d hd
    exact ⟨v,ih hv,he⟩

omit [CompactSpace K] in
theorem Derivative.covariant (h : Derivative d f g) (hf : Covariant χ f) : Covariant χ g := by
  intro s k
  apply (h (s.val*k)).unique
  simpa only [mul_assoc,hf s] using (h k).const_mul (χ s)

theorem initial (hD : ∀ d ∈ D, Direction d)
    (h : Extension.order {e | Direction e} f m) (hf : Covariant χ f) :
    ∃ a, Bound χ D m f a := by
  induction m generalizing f with
  | zero => exact ⟨‖f‖,hf,le_rfl⟩
  | succ m ih =>
    have aux (d) (hd : d ∈ D) : ∃ g a, Bound χ D m g a ∧ Derivative d f g := by
      obtain ⟨v,hv,he⟩ := h.2 d (hD d hd)
      have hc : Continuous v := by cases m with
                                    | zero => exact hv
                                    | succ => exact hv.1
      let g : C(K,ℂ) := ⟨v,hc⟩
      have he' : Derivative d f g := he
      obtain ⟨a,ha⟩ := ih (f := g) hv (he'.covariant hf)
      exact ⟨g,a,ha,he'⟩
    choose! v a hv using aux
    obtain ⟨b,hb⟩ := (D.finite_toSet.image a).bddAbove
    refine ⟨max ‖f‖ b,⟨hf,le_max_left _ _⟩,fun d hd ↦ ⟨v d,?_,(hv d hd).2⟩⟩
    exact (hv d hd).1.mono ((hb ⟨d,hd,rfl⟩).trans (le_max_right _ _))

end BMSZ.Analysis.StarExact.Dilation
