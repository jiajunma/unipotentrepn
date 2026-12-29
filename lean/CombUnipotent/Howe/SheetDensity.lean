import CombUnipotent.AC.Source
import CombUnipotent.Analysis.IntegralFockTopology
import CombUnipotent.Analysis.ThetaSaturation

/-!
# Density on rational coefficients of the two classical sheets

Restrict to the full preimage of the real compact form. On a double
cover the two values over each real point separate both polynomial
coefficients. This includes mixtures of the two kernel characters.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Cover

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} (s : Cover G Q)

def realCompact : Subgroup G := Q.compactGroup.comap s.rep

def compactProjection : s.realCompact →* Q.compactGroup :=
  (s.rep.comp s.realCompact.subtype).codRestrict Q.compactGroup fun k ↦ k.prop

theorem compact_surjective : Function.Surjective s.compactProjection := by
  intro k
  obtain ⟨g,hg⟩ := s.onto k.val ⟨k.prop.1.1,k.prop.2⟩
  exact ⟨⟨g,show s.rep g ∈ Q.compactGroup from hg.symm ▸ k.prop⟩,Subtype.ext hg⟩

theorem vacuum_ne (g : G) : s.vacuum g ≠ 0 := by
  have h : s.vacuum g * s.vacuum g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  exact left_ne_zero_of_mul_eq_one h

end BMSZ.ClassicalSpace.PolarOrbit.Cover
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Polynomial coefficients on the matrix projection and the two sheets. -/
def SheetCoefficient (s : Cover G Q) (f : G → ℂ) : Prop :=
  ∃ a b : Poly V, ∀ g, s.vacuum g * f g =
    ev (s.rep g).toLinearMap a + s.vacuum g * ev (s.rep g).toLinearMap b

theorem Rational.coefficient {r : G → Module.End ℂ X} (h : Rational s r)
    (x : X) (l : Dual ℂ X) : SheetCoefficient s (fun g ↦ l (r g x)) := by
  obtain ⟨A,B,ha,hb,he⟩ := h x
  obtain ⟨a,h₁⟩ := ha.profile l
  obtain ⟨b,h₂⟩ := hb.profile l
  refine ⟨a,b,fun g ↦ ?_⟩
  have d := congrArg l (he g)
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at d
  let z := Infinitesimal.point (s.rep g).toLinearMap
  exact d.trans (congrArg₂ (· + ·) (h₁ z).symm (congrArg (s.vacuum g * ·) (h₂ z).symm))

theorem SheetCoefficient.sub {f g : G → ℂ} (hf : SheetCoefficient s f)
    (hg : SheetCoefficient s g) : SheetCoefficient s (fun k ↦ f k - g k) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a-c,b-d,fun k ↦ ?_⟩
  rw [mul_sub,ha,hc,map_sub,map_sub,mul_sub]
  ring

variable [FiniteDimensional ℂ V]

theorem SheetCoefficient.dense {f : G → ℂ} (hf : SheetCoefficient s f) (hs : Sheet s)
    (h : ∀ k : s.realCompact, f k.val = 0) : ∀ g, f g = 0 := by
  obtain ⟨a,b,he⟩ := hf
  have hz (g : G) (hg : s.rep g ∈ Q.compactGroup) :
      ev (s.rep g).toLinearMap a + s.vacuum g * ev (s.rep g).toLinearMap b = 0 := by
    rw [← he,h ⟨g,hg⟩,mul_zero]
  intro g
  apply (mul_eq_zero.mp (show s.vacuum g * f g = 0 from ?_)).resolve_left (s.vacuum_ne g)
  rw [he]
  rcases hs with ⟨p,hp⟩ | ⟨c,hc,hv,_⟩
  · have h₀ : ∀ k ∈ Q.compactGroup, ev k.toLinearMap (a + p*b) = 0 := by
      intro k hk
      obtain ⟨u,rfl⟩ := s.onto k ⟨hk.1.1,hk.2⟩
      rw [map_add,map_mul,hp,hz u hk]
    have d := Q.compact_poly _ h₀ _ (s.compact g)
    rwa [map_add,map_mul,hp] at d
  · have h₀ (k) (hk : k ∈ Q.compactGroup) :
        ev k.toLinearMap a = 0 ∧ ev k.toLinearMap b = 0 := by
      obtain ⟨u,rfl⟩ := s.onto k ⟨hk.1.1,hk.2⟩
      have e := hz u hk
      have d := hz (c*u) (by rw [map_mul,hc,one_mul]; exact hk)
      rw [map_mul,hc,one_mul,map_mul,hv,neg_one_mul,neg_mul] at d
      have ha : ev (s.rep u).toLinearMap a = 0 := by linear_combination (e + d) / 2
      rw [ha,zero_add] at e
      exact ⟨ha,(mul_eq_zero.mp e).resolve_left (s.vacuum_ne u)⟩
    rw [Q.compact_poly a (fun k hk ↦ (h₀ k hk).1) _ (s.compact g),
      Q.compact_poly b (fun k hk ↦ (h₀ k hk).2) _ (s.compact g),mul_zero,add_zero]

end BMSZ.AC
