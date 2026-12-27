import CombUnipotent.Analysis.SharpKernel

/-! # A thin region about the first coordinate in each chamber -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

variable {a b D E : ℝ} {S T : Signature}

def strip (S : Signature) (ε : ℝ) := {x : Coord S.rank | moment x < ε}
def thin (S : Signature) (ε : ℝ) := (ordered S \ walls S) ∩ strip S ε

theorem strip_open (S : Signature) (ε : ℝ) : IsOpen (strip S ε) := by
  have h : Continuous (moment : Coord S.rank → ℝ) := by unfold moment; fun_prop
  exact isOpen_lt h continuous_const

theorem thin_open (S : Signature) (ε : ℝ) : IsOpen (thin S ε) :=
  (regular_open S).inter (strip_open S ε)

theorem thin_small (S : Signature) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ x ∈ thin S ε, mass x < c := by
  obtain ⟨u,hu⟩ := regular_nonempty S
  obtain ⟨ho,hp⟩ := (regular_iff S u).mp hu
  let r := min ε c / (1 + mass u + moment u)
  have hm := mass_nonneg u
  have hw := moment_nonneg u
  have h₀ : 0 < 1 + mass u + moment u := by positivity
  have hr : 0 < r := div_pos (lt_min hε hc) h₀
  have he : r * (1 + mass u + moment u) = min ε c := div_mul_cancel₀ _ h₀.ne'
  let x : Coord S.rank := fun j ↦ r * u j
  have h₁ : mass x = r * mass u := by
    simp only [mass,x,abs_mul,abs_of_pos hr,Finset.mul_sum]
  have h₂ : moment x = r * moment u := by
    simp only [moment,x,abs_mul,abs_of_pos hr,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  refine ⟨x,⟨(regular_iff S _).mpr ⟨fun j k h ↦ mul_lt_mul_of_pos_left (ho j k h) hr,
    fun j ↦ mul_pos hr (hp j)⟩,?_⟩,?_⟩
  · change moment x < ε
    linarith only [min_le_left ε c,he,h₂,hr,mul_nonneg hr.le hm]
  · linarith only [min_le_right ε c,he,h₁,hr,mul_nonneg hr.le hw]

theorem escapes (S : Signature) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (hs : 0 < S.rank) :
    ∃ x ∈ thin S ε, x - axis S c ∉ ordered S := by
  obtain ⟨x,hx,hu⟩ := thin_small S hε hc
  let i : Fin S.rank := ⟨0,hs⟩
  refine ⟨x,hx,fun h ↦ ?_⟩
  have h' := h.2 i
  have hl := (le_abs_self _).trans (coord_le_mass x i)
  change 0 ≤ x i - (if i.val = 0 then c else 0) at h'
  rw [ite_eq_left (show i.val = 0 from rfl)] at h'
  linarith

end BMSZ.Analysis.Sharp
