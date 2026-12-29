import CombUnipotent.Howe.CompactContinuation
import CombUnipotent.AC.Annihilator

/-!
# Splitting the real compact representation by the covering kernel

The positive part factors through the matrix projection. On the
negative part multiplication by the vacuum cancels the deck sign.
The splitting also covers a trivial kernel and rank zero.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Regular PolynomialImage
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G K X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q} {ρ : K →* G}

variable (r : K →* Module.End ℂ X) (hs : ClassicalCover s) (hi : Function.Injective ρ)
  (ho : ∀ z : s.realCompact, ∃ k, ρ k = z.val)

include hs hi ho

theorem deck_split (x : X) :
    ∃ y z : X, y + z = x ∧
      (∀ k l, s.rep (ρ k) = s.rep (ρ l) → r k y = r l y) ∧
      ∀ k l, s.rep (ρ k) = s.rep (ρ l) → s.vacuum (ρ k) • r k z = s.vacuum (ρ l) • r l z := by
  rcases hs.sheets with ⟨p,hp⟩|⟨c,hc,hv,hc',_⟩
  · refine ⟨x,0,add_zero _,?_,fun k l _ ↦ by simp⟩
    intro k l h
    have e : k = l := hi (hs.faithful (Prod.ext h (by
      change s.vacuum (ρ k) = s.vacuum (ρ l)
      rw [← hp,← hp,h])))
    rw [e]
  obtain ⟨u,hu⟩ := ho ⟨c,by change s.rep c ∈ Q.compactGroup; rw [hc]; exact Q.compactGroup.one_mem⟩
  change ρ u = c at hu
  have hu' : u*u = 1 := hi (by rw [map_mul,hu,hc',map_one])
  have hxx : r u (r u x) = x := by
    change (r u * r u) x = _
    rw [← map_mul,hu',map_one]
    rfl
  let y := (2:ℂ)⁻¹ • (x + r u x)
  let z := (2:ℂ)⁻¹ • (x - r u x)
  have hy : r u y = y := by unfold y; rw [map_smul,map_add,hxx,add_comm]
  have hz : r u z = -z := by
    unfold z
    rw [map_smul,map_sub,hxx,← smul_neg,neg_sub]
  have he (k l) (h : s.rep (ρ k) = s.rep (ρ l)) : k = l ∨ k = l*u := by
    obtain ⟨p,hp⟩ := hs.square
    have e : s.vacuum (ρ k) ^ 2 = s.vacuum (ρ l) ^ 2 := by rw [← hp,← hp,h]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with e|e
    · exact .inl (hi (hs.faithful (Prod.ext h e)))
    right
    apply hi
    rw [map_mul,hu]
    apply hs.faithful
    exact Prod.ext (by change s.rep (ρ k) = s.rep (ρ l * c); rw [map_mul,hc,mul_one,h])
      (by change s.vacuum (ρ k) = s.vacuum (ρ l * c); rw [map_mul,hv,mul_neg_one,e])
  refine ⟨y,z,?_,?_,?_⟩
  · unfold y z
    rw [← smul_add,show x + r u x + (x - r u x) = x + x by abel,← two_smul ℂ,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  · intro k l h
    rcases he k l h with rfl|rfl
    · rfl
    rw [map_mul,mul_apply_eq_comp,hy]
  intro k l h
  rcases he k l h with rfl|rfl
  · rfl
  rw [map_mul,hu,map_mul,hv,mul_neg_one,map_mul,mul_apply_eq_comp,
    hz,map_neg,neg_smul,smul_neg,neg_neg]

end BMSZ.AC
