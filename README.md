# lean_nsp

Infrastructure for the forthcoming formalization of the NSP results.

## Local offline Lean experiment (2026-12-04)

**Verified:** the GitHub connector can transfer workflow artifacts into the Chat
Linux x86-64 execution container. Lean 4.34.1 and a narrow matching Mathlib
overlay both run locally, without direct Internet access or a CI run for each
proof edit.

### Reusable artifacts

The toolchain is pinned to Lean 4.34.1 (commit
`5045d0056413266e57c625dcd7c365b10e377c52`); Mathlib is pinned to
`d13f23b723b8a846827a245b89c10fc7d3f11612` (v4.34.1).

| Artifact | GitHub artifact ID | Bytes | Expires (UTC date) |
| --- | ---: | ---: | --- |
| lean-core-part-00 | 15828110655 | 314573420 | 2027-01-03 |
| lean-core-part-01 | 15827915899 | 259116834 | 2027-01-03 |
| mathlib-foundations-linux-x86_64 | 15831625574 | 147202805 | 2027-01-03 |

Source run: https://github.com/shulda/lean_nsp/actions/runs/47307683096
Split run: https://github.com/shulda/lean_nsp/actions/runs/47307938437
Foundation overlay run: https://github.com/shulda/lean_nsp/actions/runs/47316152763

Do NOT download the unsplit `lean-core-linux-x86_64` artifact using the
connector: its size (573689370 bytes) exceeds the observed per-artifact
limit of 536870912 bytes. The two parts and the overlay can be downloaded
individually using the connector's documented workflow artifact download
operation. The resulting ZIP files are mounted into the local execution
container. No credentials or proxy workarounds are needed.

### Restore in a new container

First check whether the current installation at
`/mnt/data/lean-nsp-offline/lean/bin/lean` still exists. If not, download the
three ZIP artifacts listed above, using the repository name
`shulda/lean_nsp` and artifact IDs. Use their artifact names followed by
`.zip` as filenames. Copy the checked-in restoration script into the
container, then run:

```bash
bash restore-offline.sh /mnt/data/lean-nsp-offline \
  /mnt/data/lean-core-part-00.zip \
  /mnt/data/lean-core-part-01.zip \
  /mnt/data/mathlib-foundations-linux-x86_64.zip
export PATH="/mnt/data/lean-nsp-offline/lean/bin:$PATH"
lean --version
lake --version
```

The destination must initially be empty. All component and reassembled
archive checksums are verified before extraction. On the first test, a
single 45-second execution timeout interrupted the final smoke check
after the restoration had completed; rerunning the two smoke scripts
in the restored directory independently succeeded. If needed, separate
restoration and smoke tests into shorter calls (or use an execution
session).

### Evidence and limitations

- The original workflow verified the upstream toolchain checksum and
  ran core and Mathlib elaboration tests in an isolated network namespace.
- The Chat container independently verified the archives and ran both
  smoke suites (6.2 s and 4.9 s on the first run). Core tests include
  an imported locally built module and a deliberately invalid theorem.
- A dependency-free local Lake project importing the precompiled
  Mathlib overlay via sysroot symlinks built in 3.1 s, with a no-op rebuild
  in 0.17 s and an edited leaf rebuild in 1.56 s.
- The local installation occupies about 2.4 GiB for Lean and 546 MiB for
  the Mathlib overlay. Stripping the native compiler and unused files did
  not shrink the compressed core archive much compared with the
  official release. The important improvement is the supported artifact
  transfer and local iterative checking.
- Mathlib is not complete. The initial pilot fetched three roots. The
  expanded foundation artifact additionally includes `Mathlib.Data.Fintype.Pi`,
  `Mathlib.Data.Fintype.Sigma`, `Mathlib.Data.Fintype.Prod` and
  `Mathlib.Basic.Countable.Basic`, plus their transitive dependencies.
  All 5734 overlapping files were byte-identical; 954 files were added.
  The new artifact replaces (not supplements) the old Mathlib ZIP for a
  fresh restoration. Add other actual import roots using the matching cache
  as needed.
- The sysroot overlay is a local-only convenience, not a substitute
  for a correctly pinned Mathlib dependency and independent CI in
  the actual formalization repository. A complete Mathlib Lake project
  or native C compilation is not tested by this experiment.
- Artifact retention is finite; the current local container's lifetime
  across chats is not guaranteed. Before expiry or when adding dependencies,
  regenerate using the workflow. Future runs should split the core
  before uploading, rather than doing the separate split run.

## Local project builds

The pilot Lean library is `NspFormalization`. Its ordinary `lakefile.toml`
and `lake-manifest.json` pin Mathlib; the offline workspace configuration
intentionally has no package downloads. Do not commit the scratch workspace's
manifest or build artifacts in place of the ordinary project files.

A source snapshot artifact from a Lean CI run contains `source.zip`,
`source.sha256` and `source.commit`. Download the artifact with the GitHub
connector, verify the SHA-256 and commit, and extract to a fresh directory.
The archive is the public repository only. A source snapshot can be reused
by multiple workers; check for newer changes before basing work on it.

```bash
bash tools/init-local-workspace.sh /path/to/source /path/to/worker /mnt/data/lean-nsp-offline
/path/to/worker/lake-local --wfail build
/path/to/worker/lake-local env lean Audit.lean
```

The initializer refuses to overwrite a nonempty workspace. Each worker
gets its own source and `.lake` directory; the toolchain and Mathlib overlay
are shared read-only-in-use. The scratch workspace is for iteration, not a
replacement for an exact-head CI build with the ordinary manifest.

The source transfer, two concurrent local clean builds, deliberate invalid
proof rejection in one worker without affecting the other, and workspace
initializer all passed on 2026-12-04. The first pilot Lean module and
its named audit are checked in. Actual cross-chat concurrency and new-chat
container persistence remain untested.

Only Lean, technical configuration, tests and coordination infrastructure
belong in this public repository; no private manuscript, proof notes,
or human mathematical source mapping should be copied here.

On 2026-12-04 the expanded bundle was restored into a fresh directory using
`tools/restore-offline.sh` and successfully built the eight-module library
from scratch in 10.37 seconds, then passed all named theorem audits.
The ordinary manifest remains the independent CI authority.

## Continuation and parallel workers

Read [AGENTS.md](AGENTS.md) at the start of each continuation. Do not assume
that the container or local working tree is fresh. Before creating a new
workspace, locate any existing `lake-local` and `NspFormalization.lean`
under `/mnt/data`; inspect their source files and preserve uncommitted
work. The latest main or worker head is determined through GitHub, not
from a previous chat report.

The read-only comparison helper checks all non-hidden Lean files and the
toolchain pin against a verified CI snapshot (including source.commit and
source.sha256):

```bash
python3 tools/workspace-status.py WORKSPACE ARTIFACT.zip EXPECTED_COMMIT
```

With the original snapshot from which the workspace was created, add
`--base OLD_ARTIFACT.zip --base-commit OLD_COMMIT` for a three-way comparison
(local changes, upstream changes, conflicts). Missing local files are NOT
automatically deletions to publish. Keep each worker's baseline commit,
snapshot filename and work branch in its private handoff. Put temporary
probes in a hidden .scratch directory. The tool does not copy, delete,
overwrite or push anything. It compares Lean sources, not arbitrary
configuration or notes; inspect other meaningful local files separately.

For a pull request, the CI checkout may be a merge-test commit, not the
PR head; always inspect source.commit. If no exact snapshot of a desired
head is available, compare with its actual Git tree/blob SHAs. Reuse an
existing branch/PR with the same checked tree after an interruption.
Creating blobs or a detached commit is not a completed checkpoint: ensure
a named remote branch references the commit and verify it through GitHub.

Use separate workspaces per chat, a shared toolchain only if actually
available, and separate branches. Never require access to another chat's
container. Keep a single designated integration worker, recheck current
main and CI before merge, and resolve root import/audit conflicts without
dropping either worker's modules. Checkpoint frequently, so loss of a
container need not lose a whole work window.
