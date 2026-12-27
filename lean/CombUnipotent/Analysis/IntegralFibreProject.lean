import CombUnipotent.Analysis.IntegralFibreSections
import CombUnipotent.Analysis.IntegralGoodRank

/-! # Commuting base change at a point with the source coinvariants -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module TensorProduct
open scoped Classical TensorProduct

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A M : Type*} [AddCommGroup A] [Module ℂ A] [Module (Poly V) A] [Module (Poly W) A]
  [SMulCommClass (Poly V) (Poly W) A] [SMulCommClass (Poly V) ℂ A]
  [IsScalarTower ℂ (Poly W) A]
  [AddCommGroup M] [Module (Poly V) M]
  {a : G → A → A} {u : G → M →+ M} {x : Module.End ℂ W}

abbrev tensorFibre (x : Module.End ℂ W) (R A M : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [Module (Poly W) A] [SMulCommClass R (Poly W) A]
    [AddCommGroup M] [Module R M] := Fibre (A ⊗[R] M) x

variable {ρ : G →* Module.End ℂ (tensorFibre x (Poly V) A M)}

def PureAction (a : G → A → A) (u : G → M →+ M) (x : Module.End ℂ W)
    (ρ : G →* Module.End ℂ (tensorFibre x (Poly V) A M)) : Prop :=
  ∀ g z y, ρ g ((multiple _ (point x).asIdeal).mkQ (z ⊗ₜ[Poly V] y)) =
    (multiple _ (point x).asIdeal).mkQ (a g z ⊗ₜ[Poly V] u g y)

variable (a u x)

omit [Group G] [Module ℂ A] [SMulCommClass (Poly V) ℂ A] [IsScalarTower ℂ (Poly W) A] in
theorem map_multiple :
    (multiple (A ⊗[Poly V] M) (point x).asIdeal).map
      (diagonal (Poly V) (Poly W) a u).mkQ =
      multiple (Theta (Poly V) (Poly W) a u) (point x).asIdeal := by
  unfold multiple
  rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr
    (diagonal _ _ a u).mkQ_surjective]

def project : tensorFibre x (Poly V) A M →ₗ[ℂ] Fibre (Theta (Poly V) (Poly W) a u) x :=
  ((multiple _ (point x).asIdeal).mapQ _ (diagonal (Poly V) (Poly W) a u).mkQ
    (Submodule.map_le_iff_le_comap.mp (map_multiple a u x).le)).restrictScalars ℂ

omit [Group G] in
theorem project_mk (z : A ⊗[Poly V] M) :
    project a u x ((multiple _ (point x).asIdeal).mkQ z) =
      (multiple _ (point x).asIdeal).mkQ ((diagonal (Poly V) (Poly W) a u).mkQ z) := rfl

omit [Group G] in
theorem project_surj : Function.Surjective (project (V := V) a u x) := by
  intro y
  obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective y
  obtain ⟨z,rfl⟩ := (diagonal _ _ a u).mkQ_surjective z
  exact ⟨(multiple _ _).mkQ z,rfl⟩

variable {a u x} (h : PureAction a u x ρ)

include h in
theorem projected (g : G) (z : tensorFibre x (Poly V) A M) :
    project a u x (ρ g z) = project a u x z := by
  obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective z
  induction z using TensorProduct.inductionOn with
  | tmul z y => rw [h g,project_mk,project_mk,diagonal_eq]
  | add z w hz hw => simp only [map_add,hz,hw]

include h in
theorem diagonal_moves {z : A ⊗[Poly V] M} (hz : z ∈ diagonal (Poly V) (Poly W) a u) :
    (multiple _ (point x).asIdeal).mkQ z ∈ moving ρ := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨g,v,y,rfl⟩ := hz
    rw [map_sub,← h g]
    exact diff_mem _ _ (Submodule.mem_top)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul p z _ hz =>
    rw [map_smul,scalar_fibre]
    exact Submodule.smul_mem _ _ hz

include h in
theorem project_kernel : (project (V := V) a u x).ker = moving ρ := by
  apply le_antisymm
  · intro z hz
    obtain ⟨z,rfl⟩ := (multiple _ _).mkQ_surjective z
    rw [LinearMap.mem_ker,project_mk] at hz
    have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
    rw [← map_multiple] at hm
    obtain ⟨w,hw,he⟩ := hm
    have hd : z - w ∈ diagonal (Poly V) (Poly W) a u :=
      (Submodule.Quotient.mk_eq_zero _).mp (by
        change (diagonal (Poly V) (Poly W) a u).mkQ (z-w) = _
        rw [map_sub,he,sub_self])
    have hh := diagonal_moves h hd
    have hw' : (multiple _ (point x).asIdeal).mkQ w = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hw
    rwa [map_sub,hw',sub_zero] at hh
  apply Submodule.span_le.mpr
  rintro _ ⟨g,y,_,rfl⟩
  exact LinearMap.mem_ker.mpr (by rw [map_sub,projected h,sub_self])

def baseChange (h : PureAction a u x ρ) :
    (tensorFibre x (Poly V) A M ⧸ moving ρ) ≃ₗ[ℂ] Fibre (Theta (Poly V) (Poly W) a u) x :=
  (Submodule.quotEquivOfEq _ _ (project_kernel h).symm).trans
    ((project a u x).quotKerEquivOfSurjective (project_surj a u x))

theorem baseChange_mk (h : PureAction a u x ρ) (z : tensorFibre x (Poly V) A M) :
    baseChange h ((moving ρ).mkQ z) = project a u x z := rfl

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
