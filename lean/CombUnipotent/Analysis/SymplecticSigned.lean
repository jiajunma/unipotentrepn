import CombUnipotent.Analysis.SymplecticFactor
import CombUnipotent.Analysis.DefiningCartanProper

/-!
# Matching polar and Cartan parameters, including the split D chamber
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
variable {n c z : ℕ} {t : Coord n}

def signAxis (c z : ℕ) (t : Coord n) : Axes n c z → Axes n c z
  | .inl (i,j,b) => .inl (i,j,if 0 ≤ t i then b else !b)
  | .inr i => .inr i

theorem sign_inv : Function.Involutive (signAxis c z t) := by
  rintro (⟨i,j,b⟩|u)
  · by_cases h : 0 ≤ t i <;> simp [signAxis,h]
  · rfl

theorem axis_abs (p : Axes n c z) :
    axis t (signAxis c z t p) = axis (fun i ↦ |t i|) p := by
  rcases p with ⟨i,j,b⟩|u
  · by_cases h : 0 ≤ t i
    · simp [axis,signAxis,h,abs_of_nonneg h]
    · cases b <;> simp [axis,signAxis,pm,h,abs_of_neg (lt_of_not_ge h)]
  · rfl

def signed {I : Type*} {a : I → ℝ}
    (s : Spectrum c z (fun i ↦ |t i|) a) : Spectrum c z t a where
  enum := s.enum.trans sign_inv.toPerm
  value i := by
    change a i = exp (axis t (signAxis c z t (s.enum i)))
    rw [axis_abs,s.value]

variable [FiniteDimensional ℂ V] {G : Type*} [Group G] [TopologicalSpace G]
  (M : C.MatrixModel G) (S : RootDensity.Signature) (hf : S.Fits C)

theorem canonical (g : G) :
    Nonempty (Factor (M.rep g) S.copies S.zeroWeights (M.coord S hf g)) := by
  obtain ⟨k,f,hk,hg,_,hi,hf',_⟩ := C.polar_decomposition (M.rep g)
  obtain ⟨P⟩ := hf' 1
  obtain ⟨u,hu,hu',hs⟩ := P.ordered (hi 1) S hf
  have h : M.Singular S g u :=
    ⟨_,P,by rw [hg,ClassicalSpace.polarGram_of_compact hk (hi 1)],hs⟩
  rw [← h.ordered_eq hu hu' hf]
  have hd := P.dimension S hf
  have he : ∃ B : ClassicalSpace.PositiveDiagonal (f 1) (2*S.copies*S.rank+S.zeroWeights),
      Nonempty (Spectrum S.copies S.zeroWeights u B.d) :=
    hd ▸ (show ∃ B : ClassicalSpace.PositiveDiagonal (f 1) (finrank ℂ V),
      Nonempty (Spectrum S.copies S.zeroWeights u B.d) from ⟨P,hs⟩)
  obtain ⟨B,⟨spec⟩⟩ := he
  refine ⟨k,f 1,hk,hg,?_,B,spec⟩
  intro x
  have hi' := hi 1
  rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq] at hi'
  exact congrArg (fun a : C.realGroup ↦ a.val x) hi'

theorem signed_factor (g : G) (u : Coord S.rank)
    (hu : (fun i ↦ |u i|) = M.coord S hf g) :
    Nonempty (Factor (M.rep g) S.copies S.zeroWeights u) := by
  have h := canonical M S hf g
  rw [← hu] at h
  obtain ⟨P⟩ := h
  exact ⟨P.k,P.p,P.compact,P.eq,P.reverse,P.diag,signed P.spec⟩

end BMSZ.Analysis.Symplectic
