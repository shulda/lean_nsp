# Agent workflow

This public repository contains Lean, tests and technical coordination only.
Human proofs, manuscript text, source mappings and mathematical checkpoints
belong in private `shulda/NSPs`, under `notes/asymmetric/formalization/`.
Read the private `lean-work-plan.md` and relevant checkpoints before work.

## Resume and recover (also for every “pokračuj”)

1. Check current `main`, active branches/PRs, CI and private task records. Use
   GitHub as the durable source of truth, not a previous chat summary.
2. Inspect the local container and **all workspaces belonging to your task**
   before restoring or updating anything. The usual offline Lean is
   `/mnt/data/lean-nsp-offline/lean/bin/lean`. Use `README.md` to recover
   the pinned toolchain and selected Mathlib cache from Actions artifacts if
   missing. Do not rebuild/download an already usable toolchain.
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
   `./lake-local env lean Audit.lean`. Use narrowly targeted Mathlib imports.
   Scratch lakefile/manifest and `.lake` are not the public Lake configuration.
   No `sorry`, `admit`, custom axioms, or unreported proof hypotheses in merged
   code; distinguish checked conditional theorems from discharged premises.

## Parallel workers and integration

- Stable worker names A/B; separate workspace per worker/task (e.g.
  `/mnt/data/lean-nsp-A-placement`), separate `work/A/<topic>` or
  `work/B/<topic>` branch. Never edit another worker's branch/workspace.
  Assume different chats have different containers. A shared offline bundle,
  if available, is read-only during proof builds; coordinate cache upgrades.
- Before substantial work, announce task, owned modules, base SHA and branch
  in the worker's own private status file (`lean-worker-A.md` or
  `lean-worker-B.md`). Read the other worker's status and open PRs; one writer
  per module. Agree an API before crossing task boundaries. Put reusable
  fixes in small PRs; do not silently change a shared interface.
- Save each coherent locally checked block promptly, not only at turn end.
  Use a branch and atomic multi-file commit; verify remote hashes. Label any
  incomplete recovery as WIP and keep it out of main. Each PR records exact
  source head, local build/audit, and technical scope; mathematical caveats
  and next steps go in the private status/checkpoint. Never force-push.
- A is initially integration coordinator: only the coordinator merges to
  main, after independent pinned CI and full allowlisted axiom audit on the
  intended merge tree, checking the expected PR head and current main. If
  main changed, reconcile and recheck; no blind overwrite. Workers can append
  their own imports and audit entries on their branches; the coordinator
  reconciles root `NspFormalization.lean` and `Audit.lean` by union, never by
  dropping the other branch. Each task should end with a handoff status and
  explicit unproved obligations. No automatic chat-to-chat messaging is assumed.

## Faster source transfer (optional)

A supported, checksum-verified local-to-connector path uses a temporary Library
file. Use only deliberately selected **public** Lean/tooling files, never private
proof text, credentials, the scratch manifest or build outputs. Delete only
that exact temporary Library record after verifying the GitHub blobs/commit.
The ordinary connector text/base64 transfer remains a fallback.

```bash
python tools/export_sources.py WORKSPACE /mnt/data/worker-A-packet.json \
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
