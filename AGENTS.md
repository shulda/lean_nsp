# Working instructions

- Start every continuation by reading the live main head, your work branch, open PRs and CI, and the private workboard/checkpoints. Inspect all surviving local workspaces before restoring or replacing anything. Recover unpublished edits and check exact Git blob hashes.
- Use the local pinned Lean/Mathlib toolchain; see README for artifact recovery. In an isolated workspace run `./lake-local --wfail build` and `./lake-local env lean Audit.lean`. No sorry, admit, extra axioms or weakening of theorem statements to make builds pass.
- Save coherent checked increments immediately on your own branch, not just at the end of a turn. Verify committed blobs, include new modules in the root and audit, and record precise head SHA and remaining hypotheses in the private handoff. Distinguish locally checked, committed, CI checked and merged.
- Multiple workers: own one module set and one workspace/branch each. Do not edit another worker's modules, or overwrite their branch. Shared root/Audit changes are append-only unless coordinated. Refresh main before integration; one designated integrator merges after CI against current main. Preserve nonintegrated work if a merge conflicts.
- Public repository: Lean code, tests, tooling and technical organization only. Keep all private manuscripts, proof analysis and mathematical handoffs in the private source repository.
