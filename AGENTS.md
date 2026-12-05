# Agent workflow

This public repository contains Lean, tests and technical coordination only.
Human proofs, manuscript text, source mappings and mathematical checkpoints
belong in private `shulda/NSPs`, under `notes/asymmetric/formalization/`.
Read the private `lean-workboard.md`, `lean-task-queue.json`, your numbered handoff and relevant checkpoints before work.

## Resume and recover (also for every “pokračuj”)

1. Check current `main`, active branches/PRs, CI and private task records. Use
   GitHub as the durable source of truth, not a previous chat summary.
2. Inspect the local container and **all workspaces belonging to your task**
   before restoring or updating anything. The usual v2 offline Lean is
   `/mnt/data/lean-nsp-offline-v2/lean/bin/lean`. Read the pinned source's
   `README.md` to recover the exact toolchain and dependency closure from
   one successful CI run. Never mix old and new compiled files. Preserve
   the v1 environment/workspaces if present. Do not redownload a matching
   usable bundle.
3. Get the source snapshot for the intended commit. Keep the original worker
   snapshot, the newest snapshot and any local edits separately. Use
   `python tools/workspace_status.py WORKSPACE REMOTE.zip --base BASE.zip`
   to compare exact Git blob hashes by path. Omit `--base` if unavailable.
   The script checks the archive SHA-256; verify `source.commit` against the
   intended checkout (PR CI may use a synthetic merge commit). It never writes
   to the workspace. A local-only file can be a scratch probe; inspect it.
   Never overwrite an unknown local change. Recover valuable work, recheck it
   and save it on its own branch before starting a fresh checkout. Report
   irrecoverable work and conflicts explicitly.
4. Iterate locally: `./lake-local --wfail build`, then
   `./lake-local env lean Audit.lean`. Use narrowly targeted Mathlib, CSLib and CSLib Frontier imports. Run
   `./lake-local env lean ExternalSmoke.lean` after a bundle change.
   Scratch lakefile/manifest and `.lake` are not the public Lake configuration.
   No `sorry`, `admit`, custom axioms, or unreported proof hypotheses in merged
   code; distinguish checked conditional theorems from discharged premises.

## Parallel workers and integration

- Permanent worker identities 1/2, not fixed mathematical topics. The private
  workboard and task queue are authoritative. Resume a claimed batch; if idle,
  atomically claim one available batch using the current queue file's blob SHA.
  Reserve specific module paths. On a stale SHA, reread and reconsider. Do not
  automatically steal or expire claims.
- Separate workspace per worker/task (e.g. /mnt/data/lean-nsp-1/<task>-<base>)
  and separate work/1/<task>-<unique> or work/2/<task>-<unique> branch.
  Never edit another worker's branch/workspace or reserved paths. Assume
  separate containers; shared offline bundles only if available, read-only
  during proof builds. Coordinate cache and shared interface changes.
- Record current batch, owned modules, base/snapshot, branch/head/PR,
  checked results and outstanding hypotheses in your own private
  lean-worker-1.md or lean-worker-2.md. Read both handoffs and open PRs.
  One active batch per worker; review batches retain path reservations.
- Save coherent checked increments promptly on a named remote branch;
  verify exact blobs. Label incomplete recovery as WIP, keep it out of main.
  PRs record technical scope and checks. Private handoffs record mathematical
  caveats. Never force-push. Mark a batch review when ready, done only once
  its checked result is integrated. Record precise blockers and split
  oversized tasks rather than repeatedly tackling an unbounded problem.
- The integration steward, initially worker 1 and changeable in the private
  queue, merges after independent pinned CI and full allowlisted axiom audit
  on the intended merge tree, checking expected PR head and current main.
  If main changed, reconcile and recheck. Root NspFormalization.lean and
  Audit.lean additions are the shared append-only exception; merge by union
  and deduplication, not dropping another worker's imports. No automatic
  chat-to-chat messaging is assumed.

## Faster source transfer (optional)

A supported, checksum-verified local-to-connector path uses a temporary Library
file. Use only deliberately selected **public** Lean/tooling files, never private
proof text, credentials, the scratch manifest or build outputs. Delete only
that exact temporary Library record after verifying the GitHub blobs/commit.
The ordinary connector text/base64 transfer remains a fallback.

```bash
python tools/export_sources.py WORKSPACE /mnt/data/worker-1-packet.json \
  --base-commit FULL_PARENT_SHA NspFormalization/NewModule.lean Audit.lean
```

The command writes a versioned JSON packet, with exact paths, Git blob SHAs,
and chunked base64 bytes. Upload the packet via `files__manage_library` using
its exact `container_path` (unique destination path, no overwrite), then read
its returned `file_id` via `files__read`. In a single connector script, parse
`results[0].content.join("\n")` after checking warnings and pagination; read
all pages or split the packet if necessary. Do not print the source packet to
the conversation. Check its repository and parent, check selected paths, then
for each file call `mcp__GitHub__create_blob` with `encoding:"base64"` and
`content:f.base64.join("")`. Assert the returned SHA equals `f.sha`. Build
one tree using the exact parent's tree SHA and entries
`{path:f.path,mode:"100644",type:"blob",sha:f.sha}`; verify all paths by
fetching that tree. Create the commit with the packet's parent, then create
or advance only your own branch using the documented connector operations.
For an existing branch, verify its current head and require a non-forced
fast-forward; if unsupported, create a fresh uniquely named checkpoint branch.
Do not treat blob creation alone as a saved checkpoint. Record commit/branch/PR
before deleting the temporary Library record by its returned `library_file_id`.

## External libraries and import extensions (v2)

- The ordinary Lake manifest pins CSLib Frontier and its complete compatible
  dependency closure. Do not run `lake update`, change pins, vendor external
  proofs, or add a competing complexity definition during a proof batch.
- Read the pinned external source and check exact signatures/assumptions.
  Use `Cslib.Complexity` definitions at the complexity boundary; keep internal
  sorted geometry and prove adapters instead of refactoring unrelated proofs.
- If an import is not in the local overlay, coordinate a technical batch and
  append its exact full module name to `tools/offline-imports.txt`. Open a PR;
  Lean CI builds that closure and exports checksum-verified bundle parts.
  Restore the new matching bundle in a fresh directory, following README.
  Do not overwrite another worker's environment. CI verifies all named
  `ExternalSmoke.lean` axioms and the project's transitive axiom allowlist.
- The private task queue and migration/handoff notes remain authoritative.
  Do not claim proof work during a coordinated migration freeze; resume only
  after the checked new baseline is integrated and the user resumes work.
