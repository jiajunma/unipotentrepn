import CombUnipotent.Orbit.ParabolicShear

/-! # Two equivariant maps with the same kernel differ by an equivariant automorphism -/

noncomputable section
namespace BMSZ.Orbit
open Module LinearMap Hermitian

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  {I : V →ₗ⋆[ℂ] V} {J : U →ₗ⋆[ℂ] U} {q : Bool}
  {f g : V →ₗ[ℂ] U}

/-- First identify the images. Two stable complements have equal
complex dimension and carry the same real or quaternionic structure. -/
theorem Intertwines.automorphism (hf : Intertwines I J f) (hg : Intertwines I J g)
    (hj : JSquare q J) (h : LinearMap.ker f = LinearMap.ker g) :
    ∃ e : U ≃ₗ[ℂ] U, Intertwines J J e.toLinearMap ∧ ∀ x, e (f x) = g x := by
  obtain ⟨B,hb,he⟩ := hf.factor hg hj hj h.le
  obtain ⟨p,hp,hi,hr⟩ := hj.projection hf.range
  obtain ⟨r,ht,hj',hs⟩ := hj.projection hg.range
  have hd : finrank ℂ (LinearMap.ker p) = finrank ℂ (LinearMap.ker r) := by
    have h₁ : LinearMap.range p = LinearMap.range f := le_antisymm
      (by rintro _ ⟨x,rfl⟩; exact hi x) (fun y hy ↦ ⟨y,hr y hy⟩)
    have h₂ : LinearMap.range r = LinearMap.range g := le_antisymm
      (by rintro _ ⟨x,rfl⟩; exact hj' x) (fun y hy ↦ ⟨y,hs y hy⟩)
    have hrp := p.finrank_range_add_finrank_ker
    have hrr := r.finrank_range_add_finrank_ker
    have hrf := f.finrank_range_add_finrank_ker
    have hrg := g.finrank_range_add_finrank_ker
    rw [h₁] at hrp
    rw [h₂] at hrr
    rw [h] at hrf
    omega
  obtain ⟨c,hc⟩ := (hj.restrict hp.ker).equiv (hj.restrict ht.ker) hd
  let t := (1 - p : Module.End ℂ U).codRestrict (LinearMap.ker p) fun x ↦
    mem_ker.mpr (show p (x - p x) = 0 by rw [map_sub,hr _ (hi x),sub_self])
  let A := B ∘ₗ p + (LinearMap.ker r).subtype ∘ₗ c.toLinearMap ∘ₗ t
  have ha (x) : A x = B (p x) + (c (t x) : U) := rfl
  have hJ : Intertwines J J A := by
    intro u
    have ht' : t (J u) = hp.ker.op (t u) := by
      apply Subtype.ext
      change J u - p (J u) = J (u - p u)
      rw [map_sub,hp]
    have hc' : J (c (t u)) = c (hp.ker.op (t u)) := congrArg Subtype.val (hc _)
    rw [ha,ha,map_add,hb,hp,hc',ht']
  have hinj : Function.Injective A := ker_eq_bot.mp <| eq_bot_iff.mpr fun u hu ↦ by
    obtain ⟨v,hv⟩ := hi u
    have hz := mem_ker.mp hu
    rw [ha,← hv,he] at hz
    have hw := congrArg r hz
    rw [map_add,hs _ (mem_range_self g v),mem_ker.mp (c (t u)).prop,add_zero,map_zero] at hw
    have hv' : p u = 0 := hv.symm.trans (mem_ker.mp (h.ge (mem_ker.mpr hw)))
    rw [hw,zero_add] at hz
    have h₀ : c (t u) = 0 := Subtype.ext hz
    have ht' : u - p u = 0 := congrArg Subtype.val (c.map_eq_zero_iff.mp h₀)
    rwa [hv',sub_zero] at ht'
  refine ⟨LinearEquiv.ofBijective A
    ⟨hinj,(injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩,hJ,?_⟩
  intro v
  have hz : t (f v) = 0 := Subtype.ext (show f v - p (f v) = 0 by
    rw [hr _ (mem_range_self _ _),sub_self])
  change A (f v) = g v
  rw [ha,hz,map_zero,Submodule.coe_zero,add_zero,hr _ (mem_range_self _ _),he]

theorem Intertwines.automorphism_on {S : Submodule ℂ V} (hS : Stable I S)
    (hf : Intertwines I J f) (hg : Intertwines I J g)
    (hj : JSquare q J) (h : S ⊓ LinearMap.ker f = S ⊓ LinearMap.ker g) :
    ∃ e : U ≃ₗ[ℂ] U, Intertwines J J e.toLinearMap ∧ ∀ x ∈ S, e (f x) = g x := by
  have hp : Intertwines hS.op J (f.comp S.subtype) := fun x ↦ hf x
  have hq : Intertwines hS.op J (g.comp S.subtype) := fun x ↦ hg x
  have he : LinearMap.ker (f.comp S.subtype) = LinearMap.ker (g.comp S.subtype) := by
    ext x
    exact ⟨fun hx ↦ (show (x : V) ∈ S ⊓ LinearMap.ker g by rw [← h]; exact ⟨x.prop,hx⟩).2,
      fun hx ↦ (show (x : V) ∈ S ⊓ LinearMap.ker f by rw [h]; exact ⟨x.prop,hx⟩).2⟩
  obtain ⟨e,hr,hh⟩ := hp.automorphism hq hj he
  exact ⟨e,hr,fun x hx ↦ hh ⟨x,hx⟩⟩

end BMSZ.Orbit
