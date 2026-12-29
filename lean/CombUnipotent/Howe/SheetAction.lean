import CombUnipotent.Howe.SheetVector

/-!
# Rational continuation of locally finite actions

Continue the linearity identities and then each variable of the group
law. The real lifts used here range over the whole preimage of the
compact matrices in the algebraic group.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Regular PolynomialImage
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V G K X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q} {ρ : K →* G}

variable [FiniteDimensional ℂ V] (r : K →* Module.End ℂ X)
  (hs : Sheet s) (hρ : ∀ z : s.realCompact, ∃ k, ρ k = z.val)

include hs hρ

theorem rational_unique {p q : G →* Module.End ℂ X}
    (hp : Rational s p) (hq : Rational s q)
    (h : ∀ k, p (ρ k) = q (ρ k)) : p = q := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro x
  refine hp.intertwines hq hs LinearMap.id ?_ g x
  intro z y
  obtain ⟨k,hk⟩ := hρ z
  rw [← hk,h]
  rfl

theorem sheet_action (h : ∀ x, ∃ f : G → X, SheetVector s f ∧ ∀ k, f (ρ k) = r k x) :
    ∃! q : G →* Module.End ℂ X, Rational s q ∧ ∀ k, q (ρ k) = r k := by
  choose T hT ht using h
  let R (g : G) : Module.End ℂ X := {
    toFun x := T x g
    map_add' x y := by
      refine (hT _).continue_eq ((hT x).add (hT y)) hs ?_ g
      intro z
      obtain ⟨k,hk⟩ := hρ z
      rw [← hk,ht,ht,ht,map_add]
    map_smul' c x := by
      rw [RingHom.id_apply]
      refine (hT _).continue_eq ((hT x).post (c • LinearMap.id)) hs ?_ g
      intro z
      obtain ⟨k,hk⟩ := hρ z
      rw [← hk,ht,ht,map_smul]
      rfl }
  have hr (k : K) : R (ρ k) = r k := LinearMap.ext fun x ↦ ht x k
  have h1 : R 1 = 1 := by simpa only [map_one] using hr 1
  have hm (g l : G) : R (g*l) = R g * R l := by
    apply LinearMap.ext
    intro x
    refine ((hT x).right l).continue_eq (hT (R l x)) hs ?_ g
    intro z
    obtain ⟨k,hk⟩ := hρ z
    rw [← hk,ht]
    refine ((hT x).left (ρ k)).continue_eq ((hT x).post (r k)) hs ?_ l
    intro t
    obtain ⟨u,hu⟩ := hρ t
    rw [← hu,← map_mul,ht,ht,map_mul]
    rfl
  let q : G →* Module.End ℂ X := ⟨⟨R,h1⟩,hm⟩
  have hq : Rational s q := by
    intro x
    obtain ⟨f,b,⟨a,ha,hf⟩,⟨c,hc,hb⟩,e⟩ := hT x
    refine ⟨a,c,ha,hc,fun g ↦ ?_⟩
    rw [hf,hb]
    exact e g
  exact ⟨q,⟨hq,hr⟩,fun _ h' ↦ rational_unique hs hρ h'.1 hq
    (fun k ↦ (h'.2 k).trans (hr k).symm)⟩

end BMSZ.AC
