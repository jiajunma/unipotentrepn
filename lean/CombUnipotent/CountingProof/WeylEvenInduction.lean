import CombUnipotent.CountingProof.WeylOuterInduction
import CombUnipotent.Specht.OddTrace

/-!
# Ordinary induction through the kernel of a quadratic character

For a positive signed rank the restriction of a full representation induces
back to the sum of that representation and its parity twist. The formula
at rank zero has just one summand.
-/

noncomputable section
namespace BMSZ.Counting.Induction
open Representation Wreath SignedPerm Paired

variable {H G V : Type} [Group H] [Group G] [AddCommGroup V] [Module ℂ V]
  {i : H →* G} {χ : G →* ℂ} {t : G} (h : Double i χ t) (ρ : Representation ℂ G V)

include h in
theorem cover (g : G) : ∃ a, i a * g = 1 ∨ i a * g = t⁻¹ := by
  obtain ⟨⟨b,a⟩,ha⟩ := h.coordinates.surjective g⁻¹
  change Double.rep t b * i a = g⁻¹ at ha
  refine ⟨a,?_⟩
  cases b
  · left
    change 1 * i a = g⁻¹ at ha
    rw [one_mul] at ha
    rw [ha,inv_mul_cancel]
  · right
    change t * i a = g⁻¹ at ha
    rw [← mul_right_inj t,← mul_assoc,ha,inv_mul_cancel,mul_inv_cancel]

theorem sumDiff_bijective (t : G) :
    Function.Bijective (fun p : V × V ↦ (p.1 + ρ t p.2,p.1 - ρ t p.2)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun p ↦ ((2 : ℂ)⁻¹ • (p.1 + p.2),ρ t⁻¹ ((2 : ℂ)⁻¹ • (p.1 - p.2))),?_,?_⟩
  · rintro ⟨x,y⟩
    refine Prod.ext ?_ ?_
    · change (2 : ℂ)⁻¹ • (x + ρ t y + (x - ρ t y)) = x
      module
    · change ρ t⁻¹ ((2 : ℂ)⁻¹ • (x + ρ t y - (x - ρ t y))) = y
      rw [show (2 : ℂ)⁻¹ • (x + ρ t y - (x - ρ t y)) = ρ t y by module,rep_cancel']
  · rintro ⟨x,y⟩
    refine Prod.ext ?_ ?_
    · change (2 : ℂ)⁻¹ • (x + y) + ρ t (ρ t⁻¹ ((2 : ℂ)⁻¹ • (x - y))) = x
      rw [rep_cancel]
      module
    · change (2 : ℂ)⁻¹ • (x + y) - ρ t (ρ t⁻¹ ((2 : ℂ)⁻¹ • (x - y))) = y
      rw [rep_cancel]
      module

def diagonal (V : Type) [AddCommGroup V] [Module ℂ V] : V →ₗ[ℂ] V × V :=
  LinearMap.id.prod LinearMap.id

include h in
theorem diagonal_bijective : Function.Bijective
    ((diagonal V).coprod (ρ.prod (twist χ ρ) t ∘ₗ diagonal V)) := by
  change Function.Bijective (fun x : V × V ↦ (x.1 + ρ t x.2,x.1 + χ t • ρ t x.2))
  simp only [h.odd,neg_one_smul,← sub_eq_add_neg]
  exact sumDiff_bijective ρ t

/-- The two coordinates of the extension differ by the character. -/
def double (h : Double i χ t) : (ind i (ρ.comp i)).Equiv (ρ.prod (twist χ ρ)) :=
  two i _ _ (diagonal V) t (cover h) (by
    intro a v
    change (ρ (i a) v,ρ (i a) v) = (ρ (i a) v,χ (i a) • ρ (i a) v)
    rw [h.even,one_smul]) (diagonal_bijective h ρ)

theorem double_mk (g : G) (v : V) :
    double ρ h (IndV.mk i (ρ.comp i) g v) = (ρ g⁻¹ v,χ g⁻¹ • ρ g⁻¹ v) :=
  two_mk i (ρ.comp i) (ρ.prod (twist χ ρ)) (diagonal V) t (cover h) _ _ g v

variable {I : Type} [Fintype I] (σ : Representation ℂ (SignedPerm I) V)

theorem even_ind [Nonempty I] :
    Nonempty ((ind (even I).subtype (σ.comp (even I).subtype)).Equiv
      (σ.prod (twist parity σ))) := by
  obtain ⟨a,ha⟩ := (signed_cut I).odd
  exact ⟨double σ (odd_double ha)⟩

theorem even_zero [IsEmpty I] :
    Nonempty ((ind (even I).subtype (σ.comp (even I).subtype)).Equiv σ) :=
  ⟨full _ σ fun g ↦ ⟨⟨g,by simp [mem_even,parity_apply]⟩,rfl⟩⟩

end BMSZ.Counting.Induction
