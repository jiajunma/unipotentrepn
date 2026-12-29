import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.Analysis.IntegralCompactContinue

/-!
# Continuation of vector-valued functions on both sheets

Multiplying an orbit by the vacuum makes its two components a sum
of a polynomial and a vacuum times a polynomial. This condition is
preserved under translation on either side.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Regular PolynomialImage
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G K X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q} {ρ : K →* G}

def SheetVector (s : Cover G Q) (f : G → X) : Prop :=
  ∃ a b : G → X, MatrixMap s a ∧ MatrixMap s b ∧ ∀ g,
    s.vacuum g • f g = a g + s.vacuum g • b g

variable {f t : G → X}

theorem SheetVector.evaluate (hf : SheetVector s f) (l : Dual ℂ X) :
    SheetCoefficient s (fun g ↦ l (f g)) := by
  obtain ⟨_,_,⟨a,ha,he⟩,⟨b,hb,hd⟩,h⟩ := hf
  obtain ⟨p,hp⟩ := ha.profile l
  obtain ⟨q,hq⟩ := hb.profile l
  refine ⟨p,q,fun g ↦ ?_⟩
  have e := congrArg l (h g)
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,← he,← hd] at e
  exact e.trans (congrArg₂ (· + ·) (hp _).symm (congrArg (s.vacuum g * ·) (hq _).symm))

theorem SheetVector.add (hf : SheetVector s f) (ht : SheetVector s t) :
    SheetVector s (fun g ↦ f g + t g) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  obtain ⟨c,d,hc,hd,k⟩ := ht
  refine ⟨_,_,ha.add hc,hb.add hd,fun g ↦ ?_⟩
  rw [smul_add,h,k,smul_add,add_add_add_comm]

theorem SheetVector.post (hf : SheetVector s f) (l : X →ₗ[ℂ] Y) :
    SheetVector s (fun g ↦ l (f g)) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  refine ⟨_,_,ha.post l,hb.post l,fun g ↦ ?_⟩
  rw [← map_smul,h,map_add,map_smul]

variable [FiniteDimensional ℂ V]

theorem SheetVector.right (hf : SheetVector s f) (k : G) :
    SheetVector s (fun g ↦ f (g*k)) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  refine ⟨_,_,(MatrixMap.constant (s.vacuum k)⁻¹).smul (PolynomialImage.right ha k),
    PolynomialImage.right hb k,fun g ↦ ?_⟩
  have he := congrArg ((s.vacuum k)⁻¹ • ·) (h (g*k))
  rwa [map_mul,smul_add,mul_smul,mul_smul,smul_comm (s.vacuum k)⁻¹,
    inv_smul_smul₀ (s.vacuum_ne k),smul_comm (s.vacuum k)⁻¹ (s.vacuum g),
    inv_smul_smul₀ (s.vacuum_ne k)] at he

theorem SheetVector.left (hf : SheetVector s f) (k : G) :
    SheetVector s (fun g ↦ f (k*g)) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  refine ⟨_,_,(MatrixMap.constant (s.vacuum k)⁻¹).smul (ha.left k),
    hb.left k,fun g ↦ ?_⟩
  have he := congrArg ((s.vacuum k)⁻¹ • ·) (h (k*g))
  rwa [map_mul,smul_add,mul_smul,mul_smul,inv_smul_smul₀ (s.vacuum_ne k),
    inv_smul_smul₀ (s.vacuum_ne k)] at he

theorem SheetVector.continue_eq (hf : SheetVector s f) (ht : SheetVector s t)
    (hs : Sheet s) (he : ∀ k : s.realCompact, f k.val = t k.val) (g : G) : f g = t g := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub]
  exact ((hf.evaluate l).sub (ht.evaluate l)).dense hs
    (fun k ↦ by rw [he k,sub_self]) g

end BMSZ.AC
