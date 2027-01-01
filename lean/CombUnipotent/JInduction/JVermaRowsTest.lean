import CombUnipotent.JInduction.JFibreRead
import CombUnipotent.JInduction.JVermaModel
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JPowerModel
import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Standards

open Wall Module RealTorus.Coherent BMSZ.Counting.JInduction
open scoped Classical MonoidAlgebra

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}
  {U W ι : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

/-- The actual power tests agree exactly on the central fibres of the Verma elements. -/
theorem verma_supported_test (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight) [AV.RootAndCentre R] [AV.HighestCharacters Z] (d : ℕ) [Fintype R.weyl] [FiniteDimensional ℂ W] (S : Representation ℂ R.weyl W) (i : S.IntertwiningMap (R.symmetric d)) (p : (Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] W) (f : U →ₗ[ℂ] (Powers.space (E := B.h) ⊤ d)) (q : (Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] U) (hp : ∀ x, p (i x) = x) (hf : ∀ y, q (f y) = y) (s : ι → MonoidAlgebra ℂ R.weyl) (v : ι → W) (m : ι → U →ₗ[ℂ] ℂ) (ha : ∀ j x, (R.symmetric d).asAlgebraHom (s j) x = m j (q x) • i (v j)) (hS : S.IsIrreducible) (hi : Function.Injective i) (z : Coh (P.system c.χ lam)) (w : Coh (P.system c.χ lam)) (hz : vermaElement Z P c lam z ∈ supportedSpan s) (hw : vermaElement Z P c lam w ∈ supportedSpan s)  : powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam z)) = powerRead d ((R.symmetric d).asAlgebraHom (vermaElement Z P c lam w)) ↔ centralColumn S * vermaElement Z P c lam z = centralColumn S * vermaElement Z P c lam w := by
  exact supported_incomplete_power d S (R.symmetric d) i p f q hp hf s v m ha hS hi
    ⟨vermaElement Z P c lam z, hz⟩ ⟨vermaElement Z P c lam w, hw⟩

end BMSZ.Counting.Continuation.AV.Standards
