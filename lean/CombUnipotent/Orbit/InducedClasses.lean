import CombUnipotent.Orbit.OrbitMap

/-! # Appendix A on the actual orbit quotient -/

noncomputable section

namespace BMSZ.Orbit.Isotropic
open Module LinearMap ClassicalSpace Analysis SYD RealClasses Parabolic

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {hp : Isotropic C P} {s : Kind} {xs : DualPart}
  {N : Module.End ℂ (middle C P)} {L : Submodule ℂ (middle C P)}
  {w : OrbitCycle C (induceComplex s (finrank ℂ P) xs)}

/-- The geometric conditions on matrix classes, with support given
by the Appendix A representatives and coefficient by the stabilizer
index in the actual ambient centralizer. No signed diagrams occur. -/
structure InducedCycle (hp : Isotropic C P) (s : Kind) (hc : HasColumns N xs)
    (L : Submodule ℂ (middle C P)) (w : OrbitCycle C (induceComplex s (finrank ℂ P) xs)) :
    Prop where
  support : ∀ u, u ∈ w.support ↔ ∃ (Y : Module.End ℂ V) (hy : RealElement C Y)
    (hr : hp.Presents s N L Y), ofMatrix hy (hr.columns hc) = u
  weight : ∀ (Y : Module.End ℂ V) (hy : RealElement C Y) (hr : hp.Presents s N L Y),
    w (ofMatrix hy (hr.columns hc)) = orbitIndex C Y P

theorem InducedCycle.unique {hc : HasColumns N xs} (h : hp.InducedCycle s hc L w)
    {w' : OrbitCycle C (induceComplex s (finrank ℂ P) xs)}
    (g : hp.InducedCycle s hc L w') : w = w' := by
  ext u
  by_cases hu : u ∈ w.support
  · obtain ⟨Y,hy,hr,rfl⟩ := (h.support u).mp hu
    exact (h.weight Y hy hr).trans (g.weight Y hy hr).symm
  · have ht := mt ((h.support u).trans (g.support u).symm).mpr hu
    rw [Finsupp.notMem_support_iff.mp hu,Finsupp.notMem_support_iff.mp ht]

theorem AmbientCycle.classes {hc : HasColumns N xs}
    (h : hp.AmbientCycle s N xs.length L (encode w)) : hp.InducedCycle s hc L w := by
  constructor
  · intro u
    have he : label u ∈ (encode w).support ↔ u ∈ w.support := by
      rw [Finsupp.mem_support_iff,encode_at,Finsupp.mem_support_iff]
    rw [← he,h.support]
    constructor
    · rintro ⟨Y,hy,hr,he⟩
      exact ⟨Y,hy,hr,injective ((label_matrix _ _ (hr.nilpotent hc.kill)).trans he)⟩
    · rintro ⟨Y,hy,hr,rfl⟩
      exact ⟨Y,hy,hr,(label_matrix _ _ (hr.nilpotent hc.kill)).symm⟩
  · intro Y hy hr
    rw [← encode_at,label_matrix hy _ (hr.nilpotent hc.kill)]
    exact h.weight Y hy hr

/-- For any representative of the source class and every permissible
choice of (A.7), (A.4) and the index determine exactly one cycle. -/
theorem induced_iff (hp : Isotropic C P) (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second xs ≤ finrank ℂ P) (hn : RealElement hp.adapted.space N) (hc : HasColumns N xs)
    (hL : Slice hp.adapted.space N L) :
    hp.InducedCycle s hc L w ↔ w = hp.orbitMap s xs (Finsupp.single (ofMatrix hn hc) 1) := by
  have he := (hp.encoded_basis hn hc hs hk hb hL).classes (hc := hc)
  exact ⟨fun h ↦ h.unique he,fun h ↦ h.symm ▸ he⟩

/-- The integral linear extension (9.38) on conjugacy classes.
The matrix conditions here can always be met, by the preceding theorem. -/
theorem orbit_eq_938 (hp : Isotropic C P) (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second xs ≤ finrank ℂ P) (m : OrbitCycle hp.adapted.space xs)
    (a : RealClasses hp.adapted.space xs → OrbitCycle C (induceComplex s (finrank ℂ P) xs))
    (ha : ∀ v ∈ m.support, ∃ (N : Module.End ℂ (middle C P)) (hn : RealElement hp.adapted.space N)
      (hc : HasColumns N xs) (L : Submodule ℂ (middle C P)), ofMatrix hn hc = v ∧ Slice hp.adapted.space N L ∧
      hp.InducedCycle s hc L (a v)) :
    (∑ v ∈ m.support, m v • a v) = hp.orbitMap s xs m := by
  calc
    _ = ∑ v ∈ m.support, hp.orbitMap s xs (Finsupp.single v (m v)) := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨N,hn,hc,L,rfl,hl,ht⟩ := ha v hv
      rw [(hp.induced_iff hs hk hb hn hc hl).mp ht,← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
    _ = _ := by rw [← map_sum]; exact congrArg _ (Finsupp.sum_single m)

end BMSZ.Orbit.Isotropic
