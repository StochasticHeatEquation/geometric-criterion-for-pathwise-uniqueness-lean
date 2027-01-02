# A geometric criterion for pathwise uniqueness in the nonnegative stochastic heat equation

[![Lean build evidence verification](https://github.com/StochasticHeatEquation/geometric-criterion-for-pathwise-uniqueness-lean/actions/workflows/cold-build-evidence-verification.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/StochasticHeatEquation/geometric-criterion-for-pathwise-uniqueness-lean/actions/workflows/cold-build-evidence-verification.yml)
[![Zenodo DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25837900.svg)](https://doi.org/10.5281/zenodo.25837900)

**Lean verification:** Two successful cold builds, with evidence verified against the frozen source code.

This repository documents Lean-verified mathematical results obtained in a research project initiated by **Pei-Sen Li** and **Zhenyao Sun**, with substantial assistance from frontier large language models. A separate mathematical exposition is planned.

We welcome independent verification, discussion, and potential collaborations. Please contact [zhenyao.sun@gmail.com](mailto:zhenyao.sun@gmail.com). If you use or build upon these results, please cite this repository and the relevant release or commit.

## Main results

The mathematical statements, including the solution definition and main theorem, are given in [**MainResults.pdf**](https://github.com/StochasticHeatEquation/geometric-criterion-for-pathwise-uniqueness-lean/blob/main/MainResults.pdf) ([download PDF](https://github.com/StochasticHeatEquation/geometric-criterion-for-pathwise-uniqueness-lean/raw/refs/heads/main/MainResults.pdf)).

## Lean formalization

The full statement is in [`SHEOriginal.lean`](../proof/SHEOriginal.lean), under the declaration

```lean
SHEUnified.OriginalSeparation.theorem_1_2
```

This declaration formalizes the theorem stated in [MainResults.pdf](../MainResults.pdf).

- **Lean:** `v4.37.0` (see [`lean-toolchain`](../proof/lean-toolchain))
- **Mathlib revision:** `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`
- **Full proof entry:** `SHEOriginal` (not the default build target)
- **Axiom audit:** `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or additional project-specific axioms in the audited main theorem's transitive dependencies.

The axiom audit can be inspected with the following Lean commands in the pinned environment, once the complete import closure has been built:

```lean
import SHEOriginal

#check SHEUnified.OriginalSeparation.theorem_1_2
#print axioms SHEUnified.OriginalSeparation.theorem_1_2
```

## Source guide

The complete Lean project is in [`proof/`](../proof/), with every original module path preserved relative to that directory. The source lock and archived verification evidence are unchanged. The following entry points are useful for navigating the proof:

| Topic | Lean source or verification file |
| --- | --- |
| Main theorem | [`SHEOriginal.lean`](../proof/SHEOriginal.lean) |
| Measure-valued paths and driving noise | [`Unified/Paths.lean`](../proof/Unified/Paths.lean), [`Unified/Gaussian.lean`](../proof/Unified/Gaussian.lean), [`Unified/Poisson.lean`](../proof/Unified/Poisson.lean) |
| Existence and boundary geometry | [`SHEUnified/Existence.lean`](../proof/SHEUnified/Existence.lean), [`SHEUnified/Geometry.lean`](../proof/SHEUnified/Geometry.lean) |
| Spectral analysis and finite computational witnesses | [`Unified/AbsorbedSpectral/`](../proof/Unified/AbsorbedSpectral/), [`Unified/Joint104/`](../proof/Unified/Joint104/) |
| Final separation and integration | [`SeparationUnifiedOriginal.lean`](../proof/Unified/DotTakeover/SeparationUnifiedOriginal.lean) |
| Exact import graph and independent verification | [`graph.json`](../proof/verification/graph.json), [verification guide](../proof/verification/README.md) |

Upstream attribution and license notices are recorded in [`UPSTREAM.md`](../proof/UPSTREAM.md).

## Verification and reproducibility

An independent clean-source build completed on 31 December 2026 with all 17,462 project modules compiled, all 27 named theorem and axiom checks passed, 568,724 unique declarations audited, and 12 final modules replayed by the Lean kernel. The build used freshly compiled dependencies and project objects, with integrity-checked continuation across allocations and no imported build cache.

A second clean-source build completed on 1 January 2027. The original GitHub-triggered run was cancelled following a controller connection timeout; the continuation revalidated the 16,107 completed module receipts and finished all 17,462 modules, with the same 27 standard-axiom checks, 568,724 audited declarations and 12 kernel-replayed modules. The final root object SHA256 is identical to the first clean-source build. The evidence is archived in [verification/evidence/cold-resumed-20270101/](../proof/verification/evidence/cold-resumed-20270101/). The original cancelled workflow remains a cancellation, not a successful GitHub compilation.

To reproduce the build, enter `proof/` first; see the verification guide below.

The verification evidence, including the exact frozen source lock, compiler and root object hashes, and audit logs, is in [verification/evidence/cold-20261231/](../proof/verification/evidence/cold-20261231/). See [verification/README.md](../proof/verification/README.md) for the pinned environment and clean-source rebuild instructions.

## License

The original code contributions of Pei-Sen Li and Zhenyao Sun are released under the [MIT License](../LICENSE). Third-party code retains its original licenses and attribution notices; see [UPSTREAM.md](../proof/UPSTREAM.md), [LICENSE-SBM](../LICENSE-SBM), and [LICENSE-SheTheorem](../LICENSE-SheTheorem). The mathematical exposition in MainResults.pdf is not covered by the code license.
