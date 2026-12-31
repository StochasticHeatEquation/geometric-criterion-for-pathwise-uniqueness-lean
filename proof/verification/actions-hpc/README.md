# Manual independent HPC verification

This is a repository-scoped Windows self-hosted controller, not a GitHub-hosted
compiler. Dispatch the **Lean verification** workflow only on the approved
`main` commit, provide that exact commit SHA, and explicitly approve the
single 96-CPU / 320-GiB allocation (maximum 16 hours). No other event launches it.

The controlled HPC environment must already contain the stock Lean 4.37.0 Linux
binary, the frozen source-only tree and nine pinned clean dependency-source
checkouts, Python 3.11, and the exact archived offline driver. The driver hash
is checked against the published record. The runner needs Git, Python 3.11
and OpenSSH; configure its local environment with:

- `SHE_HPC_SSH_HOST`: previously verified SSH hostname or host alias
- `SHE_HPC_SSH_USER`: already authorized login identity (optional if alias sets it)
- `SHE_HPC_SSH_PORT`: port, default 22
- `SHE_HPC_SSH_KEY`: local dedicated key file, never committed
- `SHE_HPC_ROOT_REL`: approved immutable-input directory, relative to HPC home

Use the label `she-paracloud-controller` on the trusted dedicated runner.
Strict known-host verification is mandatory; no network policy bypass.
No protected credential is uploaded, logged or stored in Git.

The controller validates both Git blob IDs and source SHA-256s, then submits one
Slurm allocation identified by the Actions run ID and attempt. The worker
creates a fresh unique work and receipt directory, never passes `--resume`,
and never reads previous work/receipts or prebuilt dependency/project objects.
It uses local pinned source repositories and the stock toolchain; compute-node
network access is not needed. Queue bound 90 minutes; hard allocation limit
16 hours; controller polling deadline 18 hours. No automatic submission retry.
A lost SSH response does not authorize a second job. Failure/cancellation
attempts scoped cancellation, with Slurm walltime the final bound.

Only authenticated terminal Slurm completion 0:0, full exact proof/axiom/kernel
counts and root object identity, and validated new module receipts/manifests
allow a PASS. The downloadable artifact includes the new result, standard
audit logs, sanitized per-module success receipts and manifests, and checksums;
raw logs remain privately on HPC. A run is not independent if its
own fresh directory is reused.

For safety, run only trusted code reviewed on main. A persistent self-hosted
runner is not isolated from untrusted workflow code; remove the registration
and stop the runner before changing the repository to public unless a separate,
strictly isolated runner environment has been approved.
