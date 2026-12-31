# Independent verification

The theorem entry is `SHEOriginal.lean`. The `proof/` directory is the project root. Its exact 17,462-module project
closure, all source hashes, and the three pinned build configuration files are
recorded in `source-lock.json` and `graph.json`. Upstream notices remain in
`../UPSTREAM.md`, `../LICENSE-SheTheorem`, and `../LICENSE-SBM`.

## Check the frozen source (without compiling)

From the repository root, first enter the unchanged Lean project:

```sh
cd proof
```

Then run:

```sh
python3 verification/run-cold.py . /tmp/she-source-check --source-only
```

This verifies every locked file and all verification inputs against the frozen
source and exact audit code. It creates no work directory and does not verify
the proofs.

## Rebuild the complete closure from source

Use Linux x86_64, Python 3.11+, Git, libseccomp.so.2, and the stock Lean 4.37.0
Linux binary distribution. The exact Lean SHA-256 is
`d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490`
and the matching Lake executable SHA-256 is
`2242a9c340f63af2aab8b8475030e2fcffaa3f24a46ce6851747a797e9e6b429`.
The driver rejects either mismatch. It requires enough memory and disk for
the full proof closure and all fresh Mathlib dependencies. It fetches the
nine pinned open-source package revisions and runs `lake build +Mathlib:olean`
in a newly created dependency workspace (no cache retrieval).

```sh
LEAN_BIN=/absolute/path/to/lean-4.37.0-linux/bin/lean \
LEAN_JOBS=22 \
bash verification/run-cold.sh "$PWD" /absolute/new/path/she-receipts
```

The repository and source locks are checked before and after construction;
the build uses a fresh workspace whose path is the receipts path plus
`.work`. It intentionally fails if that workspace already exists. No proof
objects from an earlier run or a prebuilt Mathlib cache are used. Reduce
`LEAN_JOBS` to fit lower-capacity hardware; larger values may require more
memory.

The runtime adapter supplies Lean's `-DmaxHeartbeats=4000000` to every
project module and to the two compiled audit entry files. This raises an
elaboration resource limit, not an axiom or a mathematical assumption. The
option is required by verified source-identical modules; the stock kernel
replay remains unchanged. The independent offline continuation uses the same option.

Project concurrency is bounded both by workers and by conservative memory
admission. Each `Full16` or `Unified.Joint104.Full<number>At<number>` module
(including suffix variants), and each member of the existing heavy closure,
reserves 64 GiB in the scheduler, except `Unified.Joint104.Full7At<number>`
variants, which reserve 80 GiB except the terminal `Full7At50`
(and its suffix variants), which reserves 96 GiB. Source-identical
exclusive runs measured approximately 65.427 GiB peak RSS on the other
Full7 variants and 85.420 GiB on Full7At50. These are observed lower bounds
on capacity needed, not universal memory guarantees.
At most three builds with reservations of 64 GiB or more may run at once.
Other source files of at least 1,000,000 bytes reserve 24 GiB; smaller
modules reserve 6 GiB. These are admission estimates, not guarantees or
hard per-process memory limits; use dedicated memory and monitor actual RSS.
The default budget is the smaller of 240 GiB and 75% of the detected Linux
physical/allocation/cgroup ceiling. Before dependency construction a run
checks the largest reservation of the exact locked graph; a budget below
that reservation (currently 96 GiB) fails explicitly. This rule requires
at least 128 GiB of allocated RAM, but that is only a conservative admission
threshold, not a proof that smaller specialized configurations cannot work
or a guarantee that a complete cold build will fit or finish. The explicit
budget setting can reduce the default but cannot exceed the conservative
ceiling; it is not necessary to override this guard. A dedicated
320 GiB allocation provides more headroom. For example,

    LEAN_BIN=/absolute/path/to/lean-4.37.0-linux/bin/lean \
    LEAN_JOBS=32 LEAN_MEMORY_BUDGET_GIB=240 \
    bash verification/run-cold.sh "$PWD" /absolute/new/path/she-receipts

A lower budget or worker count may be appropriate for a smaller dedicated
allocation; the final audit still requires the same complete proof closure.
A separate offline continuation adapter supports dependency source transfer
and continuation of the same previously audited cold run; this
portable release entry remains a fresh, network-assisted source build.
Results must identify the actual runtime adapter and its execution receipts,
not infer success merely from the frozen source snapshot.

The portable helper regenerates the exact setup import paths using *fresh*
Mathlib artifacts, and the child-only small-read policy uses stock Lean's
normal read fallback for small fixed-address mappings. This does not patch
Lean, change system configuration, weaken its kernel, or discard proof
objects. See the supplied portable scripts and configuration.

Successful verification requires all of:

- complete build of the 17,462-module project graph;
- all 27 named theorem and axiom checks, exactly matching the expected
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`);
- full project closure axiom audit (568,724 unique declaration names);
- replay of the 12 final kernel modules, zero skipped unsafe or partial
  constants, and all 27 exact replayed theorem identities.

The release-path adapter preserves the existing validated build targets and
audit inputs; its first full release-path run must be completed before
claiming success from this adapter. Failure or partial completion never
writes a PASS result. Receipts include pinned dependency revisions, compiler
and object hashes, per-module logs, axiom and kernel logs, timings, and
`result.json` only after all required checks pass.

## GitHub Actions (manual full cold verification)

The workflow `../../.github/workflows/lean-verification.yml` uses the same
source lock and portable cold rebuild. It is manual-only: no push, pull
request, or schedule can launch this expensive build. Dispatch it on
`main` only after the selected release commit is frozen and a suitable dedicated
Linux x86-64 runner and the cost have been approved. Supply the exact
40-character commit SHA and approved runner label. The workflow rejects
a different commit, checks the clean checkout, verifies the stock compiler
and all proof/audit receipts, and records the actual SHA in the run summary.
It uploads only the new run's receipts, not prebuilt proof objects.

The GitHub-hosted job limit is six hours; a longer build requires an
explicitly approved self-hosted runner or a separately designed and
audited checkpoint workflow. Do not dispatch a hosted job until the
runner capacity and time limit are judged suitable. The badge reports the
latest manual run on `main`, not a general certificate for arbitrary
later commits: inspect the linked run's exact commit and receipt. An unrun, failed,
cancelled, or incomplete build is not a successful verification. No job
has been started merely by adding this workflow.
