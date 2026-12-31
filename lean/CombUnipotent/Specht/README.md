# Specht modules used in the counting proof

The eight files below are adapted from [OpenAI's Lean library for the Saxl problem](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/RepresentationTheory/Saxl)
at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`. They retain
the upstream namespace `OAI.Saxl` and the [Apache 2.0 license](LICENSE).
The original version targets Lean 4.34.1. This selection builds on
[4.38.0-rc2](../../lean-toolchain) with explicit Mathlib imports and the updated lemma for
evaluating a product of endomorphisms.

| File | Upstream sources and scope |
| --- | --- |
| Model | Model through the Specht action |
| Polytabloid | Basic on row words, then Polytabloid |
| SpechtSubmodule | SpechtSubmodule and the column alternation lemmas of HighProjection |
| SpechtDuality | SpechtDuality through the projection formula, then TableauTransport |
| SignEquivalence | SignEquivalence |
| PieriRestriction | PieriRestriction |
| ShapeRigidity | ShapeRigidity |
| SpechtClassification | SpechtClassification |

The restriction theorem produces a nonzero map for a horizontal strip.
The comparison with the column algorithm, the sign convention for a
vertical strip and subsequent counting arguments live outside the
upstream namespace.
