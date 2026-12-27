import CombUnipotent.Analysis.IntegralFockOrbit

/-! # The image filtration on the compact finite vectors of the analytic lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module MeasureTheory QuotientDual StarExact
open scoped Classical

variable {K G X Y V I : Type*} [Group K] [Group G]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] {dk : Measure K} [IsFiniteMeasure dk]
  [dk.IsMulRightInvariant] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]
  [AddCommGroup V] [Module ℂ V] [Fintype I]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y] [T2Space Y]
  [FirstCountableTopology Y] [BaireSpace Y]
  {i : K →* G} {t : G →* (Y →L[ℂ] Y)} {P : Paths V G I} {F : Layers V X}

theorem filtered_image
    (hc : ∀ y, Continuous fun k ↦ t (i k) y)
    (ha : Admissible dk i t) (A : Differential P t)
    (hf : ∀ n, FiniteDimensional ℂ (F.space n))
    (hx : ∀ x, ∃ n, x ∈ F.space n) (hg : Module.Finite (Poly V) F.Gr)
    (a : K → Module.End ℂ X) (hs : ∀ n k x, x ∈ F.space n → a k x ∈ F.space n)
    (p : X →ₗ[ℂ] Y) (hd : DenseRange p)
    (hk : ∀ k x, p (a k x) = t (i k) (p x))
    (he : ∀ u x, p (F.act u x) = A.act u (p x)) :
    ∃ (R : Layers V Y) (hR : Layers.Good P i t R) (q : F.Gr →ₗ[Poly V] R.Gr),
      Function.Surjective q ∧ ∀ k z, q (move (T := F) (a k) (fun n ↦ hs n k) z) =
        hR.compact k (q z) := by
  have hm (k : K) (y : Y) (hy : y ∈ p.range) : t (i k) y ∈ p.range := by
    obtain ⟨x,rfl⟩ := hy
    exact ⟨_,hk _ _⟩
  have ho (y) (hy : y ∈ p.range) : FiniteOrbit i t y := by
    obtain ⟨x,rfl⟩ := hy
    obtain ⟨n,hn⟩ := hx x
    have := hf n
    apply Submodule.finiteDimensional_of_le (S₂ := (F.space n).map p)
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨_,hs _ _ _ hn,hk _ _⟩
  have hG : Layers.Good P i t (F.image p _ he) := by
    refine ⟨fun y ↦ by rw [map_one]; rfl,fun g l y ↦ by rw [map_mul]; rfl,
      ⟨A,rfl⟩,?_,?_,?_,F.image_finite _ _ he⟩
    · rintro n k _ ⟨x,hx,rfl⟩
      exact ⟨_,hs _ _ _ hx,hk _ _⟩
    · intro n
      have := hf n
      change FiniteDimensional ℂ ((F.space n).map p)
      infer_instance
    intro y hy
    obtain ⟨x,rfl⟩ := finite_mem_of_dense hc ha (R := p.range) hd hm ho hy
    obtain ⟨n,hn⟩ := hx x
    exact ⟨n,x,hn,rfl⟩
  refine ⟨_,hG,_,F.onto_image _ _ he,fun k z ↦ ?_⟩
  obtain ⟨w,rfl⟩ := F.lower.mkQ_surjective z
  apply congrArg (F.image p _ he).lower.mkQ
  exact Subtype.ext (funext fun n ↦ hk k (w.val n))

end BMSZ.Analysis.SectionTen.Moment.Fock
