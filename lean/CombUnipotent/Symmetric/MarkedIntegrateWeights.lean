import CombUnipotent.Symmetric.MarkedIntegrateGenerators

/-! # The exact multiset of a finite eigenbasis on an integrated fibre -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Continuation.Wall

attribute [local instance 100] LieRing.ofAssociativeRing

variable {D : LieData} (B : Flag D) {ι : Type} [Fintype ι]

def eigenLabels (ω : ι → B.Weight) : Multiset (⊤ : AddSubgroup B.Weight) :=
  Finset.univ.val.map (fun i ↦ ⟨ω i, by trivial⟩)

theorem eigenLabels_mem (ω : ι → B.Weight) (i : ι) :
    (⟨ω i, by trivial⟩ : (⊤ : AddSubgroup B.Weight)) ∈ eigenLabels B ω :=
  Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem eigenLabels_count (ω : ι → B.Weight) (u : (⊤ : AddSubgroup B.Weight))
    [DecidableEq (⊤ : AddSubgroup B.Weight)] :
    (eigenLabels B ω).count u =
      (Finset.univ.filter (fun i ↦ (⟨ω i, by trivial⟩ : (⊤ : AddSubgroup B.Weight)) = u)).card :=
  label_multiplicity (fun i ↦ (⟨ω i, by trivial⟩ : (⊤ : AddSubgroup B.Weight))) u

theorem eigenbasis_weights {M : Fibre D.U} (b : Basis ι ℂ M.V)
    (ω : ι → B.Weight) (hb : B.EigenBasis b ω) :
    Flag.Roots.WeightsOf (B := B) ⊤ M (eigenLabels B ω) := by
  let e := Fintype.equivFin ι
  let w : ι → (⊤ : AddSubgroup B.Weight) := fun i ↦ ⟨ω i, by trivial⟩
  change Flag.Roots.WeightsOf (B := B) ⊤ M (Finset.univ.val.map w)
  rw [reindexed_multiset w e]
  exact diagonal_weights_of M (b.reindex e) (fun j ↦ w (e.symm j))
    (reindexed_eigenvector b ω hb e)

variable {A : SmoothGroup} {F : RealFormData A D}
  (S : RealSetting F) (e : D.L ≃ₗ⁅ℂ⁆ S.complex.L)
  (he : ∀ X, e (F.j.map X) = S.identify.map (S.ι.diff X))
  {U : Type} [AddCommGroup U] [Module ℂ U]

theorem derived_eigenbasis (r : D.L →ₗ⁅ℂ⁆ End ℂ U)
    (b : Basis ι ℂ U) (ω : ι → B.Weight)
    (hb : ∀ i (H : B.h), r H.val (b i) = ω i H • b i) :
    B.EigenBasis (M := derivedFibre D r) b ω := by
  intro i H
  exact (derivedFibre_gen r H.val (b i)).trans (hb i H)

include he in
theorem integrated_weight (r : D.L →ₗ⁅ℂ⁆ End ℂ U)
    (δ : Representation ℂ S.C.G U)
    (hd : ∀ X v (L : Dual ℂ U), S.C.Differential X (fun g ↦ L (δ g v))
      (L (r (e.symm (S.identify.map X)) v)))
    (b : Basis ι ℂ U) (ω : ι → B.Weight)
    (hb : ∀ i (H : B.h), r H.val (b i) = ω i H • b i) (i : ι) :
    ∃ (M : Fibre D.U) (s : Multiset (⊤ : AddSubgroup B.Weight)),
      Integrates S M ∧ Flag.Roots.WeightsOf (B := B) ⊤ M s ∧ ⟨ω i, by trivial⟩ ∈ s :=
  ⟨derivedFibre D r, eigenLabels B ω, derivedFibre_integrates S e he r δ hd,
    eigenbasis_weights B (M := derivedFibre D r) b ω (derived_eigenbasis B r b ω hb),
    eigenLabels_mem B ω i⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
