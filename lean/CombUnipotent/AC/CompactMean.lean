import CombUnipotent.AC.CompactCoefficients

/-! # Exactness of compact differences for the full classical cover -/

noncomputable section
namespace BMSZ.AC.Compact
open Module Analysis.SectionTen.Moment OrbitFibre ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {a : G → Module.End ℂ X} {b : G → Module.End ℂ Y}

variable [FiniteDimensional ℂ V]

theorem full_mean (hs : ClassicalCover s) :
    ∃ R : Dual ℂ (G → ℂ), (∀ c, R (fun _ ↦ c) = c) ∧
      ∀ f ∈ CoverRing.ring s, ∀ g : G, R (fun k ↦ f (k*g)) = R f := by
  have h : Projectable.{0} s (⊤ : Subgroup G).subtype := by
    intro E _ _ _ D hd U hu
    obtain ⟨F,hF,hr,he⟩ := projectable s (D := D) hd U
      (show Invariant (D.comp (MonoidHom.id G)) U from fun g ↦ hu ⟨g,Subgroup.mem_top g⟩)
    exact ⟨F,hF,hr,fun g ↦ he g.val⟩
  obtain ⟨R,hR,hi⟩ := Joint.has_mean hs h (fun g _ ↦ Subgroup.mem_top g)
  let p : (G → ℂ) →ₗ[ℂ] ((⊤ : Subgroup G) → ℂ) :=
    { toFun := fun f g ↦ f g.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨R.comp p,hR,fun f hf g ↦ hi f hf ⟨g,Subgroup.mem_top g⟩⟩

theorem Coefficients.strict (hb : Coefficients s b) (hs : ClassicalCover s)
    (hm : ∀ g h x, b g (b h x) = b (g*h) x) : Strict b := by
  obtain ⟨R,hR,hi⟩ := full_mean hs
  intro W _ x hx h
  let D := inside b W
  apply (Submodule.Quotient.mk_eq_zero D).mp
  apply Fock.dual_ext
  intro l
  let p := l.comp D.mkQ
  let T : Y →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun y g ↦ p (b g y)
      map_add' := fun _ _ ↦ funext fun _ ↦ by rw [map_add,map_add]; rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ by rw [map_smul,map_smul]; rfl }
  have ht : delta b ≤ (R.comp T).ker := by
    refine inside_le _ fun g y _ ↦ ?_
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero,LinearMap.comp_apply,LinearMap.comp_apply]
    have eq : T (b g y) = fun k ↦ p (b (k*g) y) := funext fun k ↦ congrArg p (hm k g y)
    rw [eq]
    exact hi _ (hb y p) g
  have eq : T x = fun _ ↦ p x := by
    funext g
    exact congrArg l ((Submodule.Quotient.eq D).mpr (diff_mem b g x hx))
  have hh := LinearMap.mem_ker.mp (ht h)
  rw [LinearMap.comp_apply,eq,hR] at hh
  rw [map_zero]
  exact hh

variable (hs : ClassicalCover s) (hb : Coefficients s b)
  (hm : ∀ g h y, b g (b h y) = b (g*h) y)
  {f : X →ₗ[ℂ] Y} (he : ∀ g x, f (a g x) = b g (f x))

include hs hb hm he

theorem preimage (hf : Function.Injective f) : (delta b).comap f = delta a :=
  (hb.strict hs hm).preimage he hf

theorem clear (P : Module.End ℂ X) (hp : ∀ g u, P (a g u) = a g (P u))
    (hk : ∀ z, f z = 0 → ∃ n : ℕ, (P ^ n) z = 0)
    (x : X) (hx : f x ∈ delta b) : ∃ n : ℕ, (P ^ n) x ∈ delta a :=
  (hb.strict hs hm).clear he P hp hk x hx

end BMSZ.AC.Compact
