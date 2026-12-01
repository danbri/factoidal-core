---
name: agent-worktree-hygiene
description: Lessons from a large disk-recovery pass on a Mac shared by Claude Code and Codex agents. Covers how agent worktrees, cargo/Lake output and VMs fill a disk; how to find unsaved work and rescue it without touching another agent's checkout; how to tell "unique work" from noise; and the safety rules for deleting local checkouts and merged GitHub branches. Complements cleanup-and-recovery. Use before removing any worktree or branch, when free disk is low, or when finishing a task in a worktree.
---

# Agent worktree hygiene

Read [`cleanup-and-recovery`](../cleanup-and-recovery/SKILL.md) first; this skill adds lessons learned the hard way.

## 1. Where the space actually goes

- **`/private/tmp/<repo>-<issue>-*` worktrees are real work, not scratch.**
  - Agents create dozens of them. A factoidal-core worktree is ~0.7 GiB of source before any build, and much more once cargo `target/` or `.lake/` exist.
  - macOS clears `/tmp` only at reboot, and **a reboot destroys any unrescued work there.**
- **Cargo target dirs left in `/tmp` carry a `CACHEDIR.TAG`.** That marks them as regenerable, so they're safe to delete once idle.
- **On APFS, `du` overstates what a deletion frees,** because clones share blocks. Judge by the change in `df` free space, not by `du`.
- **Podman machines are raw disk images that only grow.**
  - The *default* connection matters: tools that run plain `podman` target it.
  - Keep the rig VM as the default (or set `FOAFNAUT_PODMAN_CONNECTION`) before retiring any other machine.

## 2. Finding unsaved work

For every checkout, check each of these:
- `git status --porcelain`
- `git rev-list --count HEAD --not --remotes`, which counts commits on *no* remote ref
- the same count for each local branch
- `git stash list`

Two traps:
- **Don't strip porcelain output.** The leading space of `" M path"` is part of the format, and stripping it corrupts the first path.
- **"Recently active" checks must prune `.git`** (`find P -name .git -prune -o -mmin -180 -print -quit`). Otherwise your own `git status` refreshes `.git/index` and every checkout looks active.

## 3. Rescue without disturbing the agent that owns the checkout

Never commit, stash, switch or reset in someone else's worktree. Snapshot it through a throwaway index instead:

```sh
export GIT_INDEX_FILE=$(mktemp -u)
git read-tree HEAD && git add -A        # honours .gitignore; leave out files > 50 MB
tree=$(git write-tree); unset GIT_INDEX_FILE
c=$(git commit-tree "$tree" -p HEAD -m "[skip ci] rescue: WIP from <path>")
git push <private-mirror> "${c}:refs/heads/rescue/<date>/<label>"   # zsh: write "${c}:refs…"; plain "$c:r" is a modifier
git ls-remote <private-mirror> refs/heads/rescue/<date>/<label>       # verify
```

- **Push to a private mirror, never to factoidal-core itself.**
  - It is public, so untracked files can leak.
  - Many workflows run on `push: branches: ['**']`, so a push costs CI.
  - Always put `[skip ci]` in the tip commit, and turn Actions off on the mirror.
- **Make labels unique per path** (for example, append a short hash), and make re-runs idempotent. If the ref already holds the same tree and parents, that counts as OK. Otherwise use `-2`, `-3`… and never force-push.
- **Shallow or partial clones can't push history to an empty repo.** Push a parentless commit of the tree, plus a `RESCUE-INFO.txt` holding the original SHAs and patches.
- **Repos with no commits:** use `read-tree --empty` and a parentless commit.

## 4. Is it treasure? Compare content, not commit IDs

For each changed file:
1. Hash the current content (`git hash-object`).
2. Compare it with the same path on `origin/main`, on the worktree's own branch, and on every remote branch sharing the issue number.

Content that matches nowhere is the only part worth keeping. Typically a few hundred lines out of a ~0.7 GiB worktree.

- **Prefer attaching it as a patch on the issue.** Put it in a `<details>` block, record the exact base commit, and keep each comment under 65,536 characters. This avoids creating yet another `wip/` branch, and branch clutter is itself a problem.

## 5. Deleting safely

- **Everything goes through a plan file.** Give each action a stable ID (`<timestamp>-<kind>#n`), never "tier 1": such labels get confused across days. Make the dry run the default, re-check every condition when the action actually runs, and log every action with free space before and after.
- **Clean worktrees:** use `git worktree remove` **without** `--force`, so git refuses if anything changed.
- **Dirty worktrees:** use `--force` only after re-snapshotting and showing the tree equals a rescue commit that `ls-remote` confirms on the mirror.
- **Never `rm -rf` with globs or a relative path.** Delete only exact absolute paths, after these checks: not a symlink, not a mount point, not a top-level project dir, not on the keep list.
- **Merged remote branches:** delete a branch only if all of these hold.
  - Its tip is in the default branch (compare `ahead_by == 0`, re-checked live).
  - Its SHA is unchanged since planning.
  - It isn't protected, has no open PR (as head or base), and wasn't updated in the last 24h.

  Log `repo, branch, sha` and a restore command. GitHub deletions need the owner's explicit OK **each time**.

## 6. When you finish a task in a worktree

Push the branch, or attach the patch to the issue. Then `git worktree remove <path>`. A pushed branch doesn't need a checkout.
