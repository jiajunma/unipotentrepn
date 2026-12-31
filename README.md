# Special unipotent representations of real classical groups

[Read the blueprint](https://jiajunma.github.io/unipotentrepn/reader.html) ·
[Explore the proof atlas](https://bmsz-proof-atlas-95.hoxide.chatgpt.site) ·
[Written proof audit](lean/blueprint/papers/written.md) ·
[Download the blueprint PDF](https://jiajunma.github.io/unipotentrepn/blueprint.pdf) ·
[Look up a paper result](lean/blueprint/papers/entries.tsv) ·
[Corrections](papers/BMSZ_correction.pdf)

Dan Barbasch, Jia-jun Ma, Binyong Sun and Chen-Bo Zhu (BMSZ) study the special
unipotent representations of a real classical group attached to a nilpotent
orbit in the dual Lie algebra. Their two papers count these representations,
construct them and prove their unitarity.

`unipotentrepn` is an ongoing [Lean 4 formalization](lean/CombUnipotent.lean)
of these arguments. You can [count parameters in Lean](#count-parameters-in-lean)
or [explore diagrams, local systems and theta lifts in Python](#python-experiments).

We classify simple admissible $(\mathfrak g,K)$-modules and count their
isomorphism classes with the full compact action, including components and
covering kernels. All of *Counting and reduction* uses this category.
Unitarity is a separate step that produces a unitary representation of the
specified group from an invariant positive form on the module.
See the [project scope](AGENTS.md#representation-classification-counting-and-unitarity).

## What has been proved?

The [paper index](lean/blueprint/papers/README.md) uses **A** for the
[JAMS edition of *Construction and unitarity*](https://doi.org/10.1090/jams/1082)
and **C** for [*Counting and reduction*, version 4](papers/BMSZ_counting_reduction_v4.pdf).
See the [correction index](lean/blueprint/papers/README.md#correction-index)
for changes to the printed statements.

| Result | Scope of the Lean proof |
| --- | --- |
| [A-2.1 · Unitarity](lean/CombUnipotent/Theory/PaperTheorem.lean) | **Conditional (H).** The proof covers all ten rows of Table 2.1 given the [registered assumptions](lean/CombUnipotent/LocalAssumptions.lean) and [models and comparisons for each row](lean/CombUnipotent/Theory/PaperRow.lean). |
| [A-6.15 · Unitarity of the integral quotient](lean/CombUnipotent/Analysis/NativePrescribedDual.lean) | **Proved (P).** For a unitarizable source satisfying Definition 6.14 with the prescribed smooth dual and $N\geq\nu_{s'}^+$, the quotient is unitarizable for every Haar normalization. |
| [A-9.5 · AC of normalized real parabolic induction](lean/blueprint/papers/ac/induction-proof.md) | **Conditional (H) in Lean.** The [standalone formula](lean/blueprint/papers/ac/induction-proof.md#exact-target) and [specialization proof](lean/blueprint/papers/ac/induction-proof.md#proof-in-dependency-order) compute each signed multiplicity. [Checked results and remaining comparisons](lean/blueprint/papers/ac/induction-proof.md#lean-evidence-and-missing-comparisons) track the removal of Schmid–Vilonen and `topWavefront` in [#689](https://github.com/jiajunma/unipotentrepn/issues/689). |
| [C-2.27](lean/blueprint/src/chapters/continuation.tex) and [C-8.7](lean/blueprint/src/chapters/cell_sum.tex) · Counting representations | **Conditional (H).** Lean counts the combinatorial indices. Equality with the representation count still depends on wall specialization and comparisons of Cartans and cells. |
| [C-10.11 · Signature polynomials](lean/CombUnipotent/CountingProof/PrintedRecurrence.lean) | **Proved (P).** The corrected recursions in types B and D use the exponent $r_2-1$ in both branches when $r_2>0$. |

To trace a result, find its ID in the [concordance](lean/blueprint/papers/entries.tsv)
and read `state` together with `scope`. For example, the `evidence` column
for `A-2.1` lists [`thm:paper_2_1`](https://jiajunma.github.io/unipotentrepn/reader.html#thm:paper_2_1).
Expand **Proof** there for the argument and **Lean** for links to the
declarations. The [verification ledger](lean/blueprint/papers/VERIFICATION.md)
records checked revisions and remaining hypotheses.

## Count parameters in Lean

For the dual partition `[3, 2, 2, 1]` at signature `(4, 4)`, the count is
**4 for SO(4,4)** and **8 for O(4,4)**. The full orthogonal group has an
extra determinant choice in this example.

On a local machine with [elan](https://github.com/leanprover/elan) installed,
start at the repository root. The project pins [Lean](lean/lean-toolchain)
and [Mathlib](lean/lakefile.toml). The example needs only the counting
module and its imports. On XMU, follow the [Slurm instructions](AGENTS.md#xmu-execution)
for builds and tests.

```sh
cd lean
lake exe cache get
lake build +CombUnipotent.Construction.Count:olean
```

Save this as `CountExample.lean` in `lean/` and run `lake env lean CountExample.lean`
from that directory.

```lean
import CombUnipotent.Construction.Count
open BMSZ

#eval Counting.count? [3, 2, 2, 1] .D (4, 4)      -- some 4
#eval Construction.count? [3, 2, 2, 1] .D (4, 4)  -- some 8
#eval Counting.count? [2, 2] .Dstar (2, 2) .II     -- some 0
#eval Counting.count? [2, 2] .Dstar (3, 1) .II     -- none
```

The arguments are the dual partition, group type and ordered signature in
complex dimensions. List the positive row lengths in weakly decreasing order.
`some 0` means the input is valid and its index set is empty. `none` means
the partition or signature is invalid.

- [`Counting.count?`](lean/CombUnipotent/CountingProof/Count.lean) uses the
  special orthogonal convention. For nonempty very even partitions in
  type `.Dstar`, the optional last argument chooses the orbit, defaulting to `.I`.
- [`Construction.count?`](lean/CombUnipotent/Construction/Count.lean) uses
  the full orthogonal convention. In type `.D`, `count_D` proves that the
  counts agree when all rows are even and the full count doubles otherwise.

Each file contains a `count?_spec` theorem identifying the output with the
cardinality of its index set. See the proved examples for
[Counting](lean/CombUnipotent/CountingProof/MixedExamples.lean) and
[Construction](lean/CombUnipotent/Construction/Examples.lean).

## Follow a proof

| Topic | Where to start |
| --- | --- |
| Real forms and nilpotent orbits | [Orbit classification and induction](lean/docs/blueprints/INDEX.md#real-forms-and-nilpotent-orbits) and the [Kostant–Sekiguchi correspondence](lean/CombUnipotent/Cayley/Correspondence.lean) |
| Coherent continuation | [Annihilator varieties](papers/BMSZ_annihilator_varieties.pdf) and [the classical counting argument](https://jiajunma.github.io/unipotentrepn/reader.html#thm:cc_classical_route) |
| Integral estimates and theta lifts | [Corrected bounds](papers/BMSZ_integral_correction.pdf), [proofs and sharpness](papers/BMSZ_estimate_proofs.pdf) and [local Howe duality](lean/blueprint/papers/HOWE.md) |
| Counting and descent | [Combinatorial proof index](lean/docs/blueprints/INDEX.md) and [corrections to signs and recursions](papers/BMSZ_combinatorial_corrections.md) |
| Associated cycles | [Geometric comparison](lean/blueprint/papers/AC.md) and criteria for recovering labels in [good parity](lean/docs/blueprints/ac_injectivity.md) and [mixed parity](lean/docs/blueprints/mixed_ac.md) |

For open problems, the [issue index](lean/blueprint/papers/issues.md)
lists prerequisites. The [offline FormalGeyser preview](tools/formal_geyser/README.md)
checks issue dependencies against the paper index.

## Check the library and blueprint

For the full check, run the following in `lean/` after fetching the cache.

```sh
lake build
lake env lean blueprint/Audit.lean
lake env lean blueprint/Reader.lean
lake env lean test.lean
```

[Audit.lean](lean/blueprint/Audit.lean) checks that the root imports every
library module and allows only `propext`, `Classical.choice` and `Quot.sound`.
[Reader.lean](lean/blueprint/Reader.lean) checks blueprint references and
regenerates the tracked HTML reader and declaration indexes. The
[build workflow](.github/workflows/blueprint.yml) also compiles the
[PDF](lean/blueprint/src/print.tex) from the same chapters.

## Python experiments

From the repository root, create a virtual environment. The package imports
`IPython.display` even when you only use the counting functions.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt ipython
```

For the type D dual partition with eight rows of length one, the coefficient
of $p^4q^4$ counts the split signature. Evaluating at $(1,1)$ sums over
all signatures.

```python
from combunipotent.recursive import countunip

polynomial = countunip((1,) * 8, rtype="D")
print(polynomial.get((4, 4), 0))  # 8
print(polynomial(1, 1))          # 16
```

The type D recurrence takes odd rows of even total size. It counts one
choice of primitive pairs. To sum over all choices, multiply by $2^k$,
where $k$ is the number of primitive pairs. Here $k=0$. See the
[comparison with Lean](lean/docs/blueprints/program_audit.md) for marking
conventions and boundary cases.

Run a small diagram check with `python tests/test_verify_drc.py --max-size 8`.
To draw a theta lifting graph, install the Graphviz `dot` executable and run
`python tools/lift_graph.py 5,5,2,2 -t C -f pdf`. This writes `lift_tree.pdf`.
The graph uses a partition on the group side. In the [diagram API](combunipotent/drc.py),
`part2drc` takes a special partition on that side and `dpart2drc` takes a
dual partition. The [diagram tutorial](tutor.ipynb) and [counting notebook](Recursive.ipynb)
give more examples.
