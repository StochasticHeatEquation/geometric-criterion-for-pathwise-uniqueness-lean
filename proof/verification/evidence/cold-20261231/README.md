# Independent cold verification (2026-12-31)

This evidence records a completed Lean 4.37.0 source rebuild of the frozen proof
snapshot identified by development commit 018e57cc784c471c29e8b07936ead99458107ad9 and
source lock SHA-256 1388ef68804bdc1a3fd84d2e4770c26603f00e007336944049af145bde297b73. The final result is PASS:
all 17,462 project modules compiled; all 27 named declarations match the
expected axiom lists (only propext, Classical.choice, Quot.sound); the full
audit covers 568,724 unique declaration names; and the 12-module kernel replay
passed. The final SHEOriginal.olean hash is
1e5182cec732c1feb29340efb0dd3844d1c6ca38a83763c673708b6ff98590a6.

The stock Lean binary is pinned by SHA-256 d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490.
All nine public dependency source revisions were pinned and built from source
in a new dependency workspace. This is one cold run, resumed after two resource
interruptions: deterministic elaboration heartbeat limits and an allocation failure consistent with
memory-mapping exhaustion. Successful objects from this same run were hash-audited and retained;
no proof objects or Mathlib artifacts were imported from previous verification
runs. The executed runtime adapters are included exactly under runtime/.
The recovery-history.json records actual migration and scheduler receipts.
The resource adjustments changed neither frozen proof sources nor the Lean
kernel. Cumulative allocated wall time was 8h53m56s; the seconds field of
result.json is the last continuation's timing, not total allocated time.

## Evidence files

- result.json: actual terminal PASS receipt (SHA-256 d8630173e72dd36088b715043e7a82fa55b906d2c10c036004d326cd88f42f17).
- audits/: three byte-identical final audit logs and two compiled audit receipts.
- source-lock.json.gz, graph.json.gz, lake-manifest.json, lakefile.toml,
  lean-toolchain, expected-axioms.json: actual pinned verification inputs.
- project-receipts.jsonl.gz: all 17,462 successful original project receipts,
  including source, object, raw log, raw receipt hashes and normalized commands.
- fresh-dependency-build-sha256.json.gz, fresh-project-objects.json.gz:
  exact final dependency and project artifact hash manifests.
- setup-sha256.json, runtime/, recovery-history.json: actual runtime
  provenance and resource-only continuation history.
- provenance.json, raw-evidence-files.sha256.gz: private raw archive hash
  and exact per-file hashes. Raw originals are retained separately.
- SHA256SUMS: SHA-256 of every file in this directory except itself.

Compressed JSON and JSONL files use gzip; the named raw SHA-256 values refer to
their decompressed contents. Private absolute run-root paths are normalized to
<RUN_ROOT> in commands and archived failure text. The final audit logs
and executed runtime adapters are unmodified. No authentication data or
precompiled proof objects are included.

The source-lock and run evidence establish the cold verification of this exact
proof snapshot. A separate portable release driver may manage resources
differently; success of a different invocation is not asserted here.
