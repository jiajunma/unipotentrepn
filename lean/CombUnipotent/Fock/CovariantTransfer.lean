import CombUnipotent.Fock.Projective

/-! # Changing the second action in the completed tensor and quotient -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open BMSZ.Theory

variable {G H : Type} [Group G] [Group H]

/-- Change the second action through a fixed group automorphism. -/
abbrev reindex (θ : H ≃* H) (T : Action (G × H)) : Action (G × H) where
  V := T.V
  act := MonoidHom.comp T.act ((MonoidHom.id G).prodMap θ.toMonoidHom)
  cont _ := T.cont _

theorem reindex_apply (θ : H ≃* H) (T : Action (G × H)) (g : G) (h : H) (v : T.V) :
    (reindex θ T).act (g,h) v = T.act (g,θ h) v := rfl

theorem reindex_relations (θ : H ≃* H) (T : Action (G × H)) :
    (reindex θ T).relations = T.relations := by
  have he : {v | ∃ h w, v = T.act (1,θ h) w - w} =
      {v | ∃ h w, v = T.act (1,h) w - w} := by
    ext v
    constructor
    · rintro ⟨h,w,rfl⟩
      exact ⟨θ h,w,rfl⟩
    · rintro ⟨h,w,rfl⟩
      exact ⟨θ.symm h,w,by rw [θ.apply_symm_apply]⟩
  exact congrArg (fun A : Set T.V ↦ (Submodule.span ℂ A).topologicalClosure) he

theorem reindex_coinvariants (θ : H ≃* H) (T : Action (G × H)) (Z : Action G) :
    (reindex θ T).Coinvariants Z ↔ T.Coinvariants Z := by
  have hg (g : G) (v : T.V) : (reindex θ T).act (g,1) v = T.act (g,1) v := by
    rw [reindex_apply,map_one]
  unfold Action.Coinvariants
  rw [reindex_relations]
  simp only [hg]

/-- The precise small-side intertwiner. When D is the smooth dual
of the irreducible P and θ the signature-basis conjugation, this is
the form of the MVW input used in the comparison. -/
structure Comparison (θ : H ≃* H) (P D : Action H) where
  E : P.V ≃L[ℂ] D.V
  intertwines : ∀ h p, E (P.act h p) = D.act (θ h) (E p)

namespace Comparison
variable {θ : H ≃* H} {P D : Action H} (C : Comparison θ P D)
  {X T : Action (G × H)} (U : Tensor X D T)

theorem range : Set.range (fun p : X.V × P.V ↦ U.pure p.1 (C.E p.2)) =
    Set.range (fun p : X.V × D.V ↦ U.pure p.1 p.2) := by
  ext v
  constructor
  · rintro ⟨⟨x,p⟩,rfl⟩
    exact ⟨(x,C.E p),rfl⟩
  · rintro ⟨⟨x,d⟩,rfl⟩
    exact ⟨(x,C.E.symm d),by simp⟩

def tensor : Tensor (reindex θ X) P (reindex θ T) where
  pure := U.pure.compl₂ C.E.toLinearEquiv.toLinearMap
  cont := U.cont.comp (continuous_fst.prodMk (C.E.continuous.comp continuous_snd))
  total := by
    change Dense (Submodule.span ℂ (Set.range (fun p : X.V × P.V ↦
      U.pure p.1 (C.E p.2))) : Set T.V)
    rw [C.range U]
    exact U.total
  action := by
    intro g h x p
    change U.pure (X.act (g,θ h) x) (C.E (P.act h p)) = T.act (g,θ h) (U.pure x (C.E p))
    rw [C.intertwines,U.action]

theorem transfer (hu : U.Extends) : (C.tensor U).Extends := by
  intro f hf
  obtain ⟨F,hF⟩ := hu (f.compl₂ C.E.symm.toLinearEquiv.toLinearMap)
    (hf.comp (continuous_fst.prodMk (C.E.symm.continuous.comp continuous_snd)))
  refine ⟨F,?_⟩
  intro x p
  change F (U.pure x (C.E p)) = f x p
  rw [hF]
  simp

end Comparison

end BMSZ.UnitaryFock.Covariant
