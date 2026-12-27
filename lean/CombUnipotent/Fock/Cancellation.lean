import CombUnipotent.Fock.DualPair

/-! # Cancelling one pair of opposite oscillator summands -/

noncomputable section

namespace BMSZ.UnitaryFock
open BMSZ.Theory LinearMap

variable {G H K : Type} [Group G] [Group H] [Group K]
  {X T : Action (G × H)} {Y R : Action (H × K)}
  {P D : Action H} {S : Action K} {Z : Action G}

/-- Splitting off two summands in the smooth oscillator of an orthogonal sum.
The only completion property needed here is extension into the first factor. -/
structure SumModel (X : Action (G × H)) (Y : Action (H × K)) (P D : Action H) where
  pure : Y.V →ₗ[ℂ] P.V →ₗ[ℂ] D.V →ₗ[ℂ] X.V
  total : Dense (Submodule.span ℂ
    (Set.range (fun p : Y.V × P.V × D.V ↦ pure p.1 p.2.1 p.2.2)) : Set X.V)
  act : ∀ h y u v, X.act (1,h) (pure y u v) =
    pure (Y.act (h,1) y) (P.act h u) (D.act h v)
  extend : ∀ f : Y.V →ₗ[ℂ] P.V →ₗ[ℂ] D.V →ₗ[ℂ] Y.V,
    Continuous (fun p : Y.V × P.V × D.V ↦ f p.1 p.2.1 p.2.2) →
    ∃ F : X.V →L[ℂ] Y.V, ∀ y u v, F (pure y u v) = f y u v

def contract (E : DualPair P D) (Y : Action (H × K)) :
    Y.V →ₗ[ℂ] P.V →ₗ[ℂ] D.V →ₗ[ℂ] Y.V where
  toFun y := LinearMap.mk₂ ℂ (fun u v ↦ E.eval u v • y)
    (by intros; simp [add_smul]) (by intros; simp [smul_smul])
    (by intros; simp [add_smul]) (by intros; simp [smul_smul])
  map_add' y z := by ext u v; exact smul_add (E.eval u v) y z
  map_smul' c y := by ext u v; exact smul_comm (E.eval u v) c y

theorem SumModel.quotient (M : SumModel X Y P D) (E : DualPair P D)
    (hp : Nontrivial P.V) : Nonempty (RestrictQuotient X Y) := by
  have hc : Continuous fun p : Y.V × P.V × D.V ↦ contract E Y p.1 p.2.1 p.2.2 :=
    (E.cont.comp continuous_snd).smul continuous_fst
  obtain ⟨F,hF⟩ := M.extend _ hc
  change ∀ y u v, F (M.pure y u v) = E.eval u v • y at hF
  refine ⟨⟨F,?_,?_⟩⟩
  · intro h x
    let A : X.V →L[ℂ] X.V := ⟨X.act (1,h),X.cont (1,h)⟩
    let B : Y.V →L[ℂ] Y.V := ⟨Y.act (h,1),Y.cont (h,1)⟩
    suffices F.comp A = B.comp F from DFunLike.congr_fun this x
    apply ContinuousLinearMap.ext_on M.total
    rintro _ ⟨⟨y,u,v⟩,rfl⟩
    change F (X.act (1,h) (M.pure y u v)) = Y.act (h,1) (F (M.pure y u v))
    rw [M.act,hF,hF,E.invariant,map_smul]
  · obtain ⟨u,hu⟩ := exists_ne (0 : P.V)
    obtain ⟨v,hv⟩ := E.detects u hu
    intro y
    exact ⟨M.pure ((E.eval u v)⁻¹ • y) u v,by rw [hF,smul_inv_smul₀ hv]⟩

end BMSZ.UnitaryFock
