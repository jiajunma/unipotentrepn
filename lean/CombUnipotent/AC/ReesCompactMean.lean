import CombUnipotent.AC.Deck

/-! # Right invariant averaging on the whole classical compact cover
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}

theorem whole_mean (hs : ClassicalCover s) :
    ∃ R : Dual ℂ (G → ℂ), (∀ c, R (fun _ ↦ c) = c) ∧
      ∀ f ∈ CoverRing.ring s, ∀ g : G, R (fun k ↦ f (k*g)) = R f := by
  have hp : Projectable.{0} s (⊤ : Subgroup G).subtype := by
    intro E _ _ _ D hD U hU
    obtain ⟨A,ha,hr,he⟩ := projectable s hD U
      (fun g x hx ↦ hU ⟨g,Subgroup.mem_top g⟩ x hx)
    exact ⟨A,ha,hr,fun g k ↦ he g.val k⟩
  obtain ⟨R,hR,hi⟩ := Joint.has_mean hs hp (fun c _ ↦ Subgroup.mem_top c)
  let p : (G → ℂ) →ₗ[ℂ] ((⊤ : Subgroup G) → ℂ) :=
    { toFun := fun f g ↦ f g.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨R.comp p,hR,fun f hf g ↦ hi f hf ⟨g,Subgroup.mem_top g⟩⟩

theorem inverse_regular (hs : ClassicalCover s) {f : G → ℂ} (hf : f ∈ CoverRing.ring s) :
    (fun g ↦ f g⁻¹) ∈ CoverRing.ring s := by
  have mat {u : G → ℂ} (hu : MatrixMap s u) : (fun g ↦ u g⁻¹) ∈ CoverRing.ring s := by
    obtain ⟨p,hp,he⟩ := hu.inv
    rw [← funext he]
    exact CoverRing.coeff s hp (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  obtain ⟨a,b,ha,hb,he⟩ := Joint.expand hs hf
  rw [show f = _ from funext he]
  exact (CoverRing.ring s).add_mem (mat ha)
    ((CoverRing.ring s).mul_mem (CoverRing.coord s (.inr false)).prop (mat hb))

end BMSZ.AC.Rees
