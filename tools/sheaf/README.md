# SHEAF dispatch for the project library

The #799 and #793 workspaces use the XMU version of SHEAF with its library-fragment
backend. [ac_wave.py](ac_wave.py) connects the library tasks to SHEAF's
existing dispatch lock, progress ledger, provider selection, slot limits,
Slurm packing and per-rank receipt checks. Each invocation performs a single
pass and terminates. It does not start sessions on the login node.

## Integration

The private SHEAF checkout must provide `xmu_library`, `xmu_jobs`,
`xmu_progress`, `xmu_routing` and the XMU branch of `dispatch.py`.
In an idle private checkout, copy [the adapter](ac_wave.py) and
[the reviewed guidance](kimi_guidance.py) to `tools/` with their original names.
Inside the XMU branch of `tools/dispatch.py`, before its call to `xmu.main`,
use this entry point.

```python
if sys.argv[1:2] == ["ac-wave"]:
    import ac_wave
    return ac_wave.main(sys.argv[2:])
```

In `xmu_library.next_request`, immediately after `req.update(meta)` and
before constructing any retry note, include this hook.

```python
    from kimi_guidance import guided
    req = guided(req, models.SENSITIVE)
```

The hook uses the result of role selection. Its short instructions change
the prompt and its digest. They leave the goal identity, previous attempt
and retry count unchanged. The request records which instructions were sent
and a digest of their exact text. A long task retains its full statement and
proof plan. Hints fit in the remaining space, reserving room for the
diagnostic on a retry. Review the complete prompt after adding the
diagnostic. Use the original statement checklist and receipt format.

After a CPU check, distinguish a mathematical gap, an unavailable import and
a failure of the candidate on its stated goal. Record the reviewed diagnostic
for the failed task. Add a short reusable instruction only after checking
the relevant API and the actual failure. Keep it specific to the role and,
where needed, the module family. Do not include another task's code, raw
logs, private paths or service data. Review the next plan and its digest.
Stop at the first successful translation. Keep the four-attempt limit per
unchanged goal and role across instruction revisions.

Keep the current project [statement checklist](../formal_geyser/KIMI_STATEMENTS.md)
in the private SHEAF tools directory. Changes to the tool files change the
driver digest. Finish outstanding jobs first and replan before submission.
The planner checks the driver and Lean pin before reusing an earlier plan.
After a change the new request still needs separate review and release.

In the library backend use `from ac_wave import declaration_only` in
place of the old local function of that name. This handles primed local
names and multiline `letI` bindings. Keep the role receipt check, the
single-declaration lexer check and Lean elaboration. To reconsider a
previously discarded statement after a screening fix, use
`--rescreen "$ID"` on a backend with `collect(key, rescreen=True)`.
This uses the existing reply and requires an unchanged goal with no
later attempt. Review the resulting signature before assigning a proof.

The optional `missing_import` check in the adapter recognizes exactly one
prepended import from the supplied direct dependency list. The coordinator
reviews the change, retains the original candidate, compares the integrated
hash with the Lean input and records the preamble change on landing.

## Finite passes

Run from the private SHEAF root on XMU. The project CPU exemption applies.
For example, the following submits a control job to collect finished ranks
and plan the next reviewed nodes. The arguments are shell variables for
the local node names.

```bash
sbatch --parsable tools/sheaf.sbatch project-cpu-exempt ac-wave \
  --plan "$NODE_A" "$NODE_B"
```

Review the exact outbound prompts, role, hashes and source material for
each plan. In a subsequent pass release the inspected digests. Additional
plans can be requested in the same pass. The group and attempt numbers
come from SHEAF. The slot limit and starts per minute apply across passes.

```bash
sbatch --parsable tools/sheaf.sbatch project-cpu-exempt ac-wave \
  --site-proxy --collect-after --release "$ID_A:$SHA_A" "$ID_B:$SHA_B" --plan "$NODE_C"
```

With `--collect-after`, SHEAF submits one finite collection pass with
an `afterany` dependency on the distinct jobs just released. Its job ID
appears in the `collector` record. No collector is scheduled for an empty
release. The dependent pass only gathers replies and reports state.
Check the original jobs, each worker receipt and the collector log before
accepting anything. If submission is interrupted, inspect the ledger and
run a collection pass when needed. Do not release the same tasks again.

An empty pass collects completed jobs and prints a count by state.
The summary reports the available slots and identifiers of deferred plans.
Keep their original digests and check that the inputs still match before
releasing them. Repeating a release skips already submitted attempts.
Only approved digests can reach the provider. An interrupted submission
stays in the ledger for accounting before any retry.

For each statement check the signature, binders, coefficient rings and
self-check receipt before making the proof task. Review the proof and
compile it with its imports. Use `--failed ID:CHECK` for a failed proof,
`--reject ID:SHA` for a rejected draft, and `--reviewed-design ID:SHA`
for an accepted decomposition. Use `--landed ID:CHECK:COMMIT` after
verifying the integrated proof. A pass can combine these operations.
The coordinator still owns mathematical review, target comparisons,
fresh replay and publication. See [the project rules](../../AGENTS.md).

The focused tests are in [test_ac_wave.py](test_ac_wave.py). Run
`python3 -B -m unittest -v test_ac_wave` in this directory in a CPU job.
They use synthetic ledger records and do not call a model.
