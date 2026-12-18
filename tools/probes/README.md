# tools/probes — F-3 investigation corpus

Relocated at M5 acceptance (2026-12-18) from ad-hoc scratch (`tools/repro_*.ml8`,
`~/.local/tmp/m5res/`). These are the repro/characterization probes for the
**F-3 residual defect** (OPEN, pre-existing M4 baseline — see the M5 acceptance
record in `IMPLEMENTATION-PLAN.md`): heap corruption following TAIL-CALL
consumption of a `Dir.list` result.

**None of these programs is wired into any harness** (`cargo test`,
`tools/smoke.py`): the defect shapes fail or corrupt by design and must not
join the suite. Run them manually with `tools/dbg_run.py` when the F-3
instrumented root-cause investigation (an M6 prerequisite) needs them.

| Probe | Shape | Role in the characterization |
|---|---|---|
| `repro_tail2.ml8` | tail-consumer ×2 `Dir.list` | the residual defect shape itself (`2tail` in scratch) |
| `repro_nontail2.ml8` | non-tail consumer ×2 | control — documented clean |
| `repro_tail_then_manual.ml8` | tail-consumed listing, then manual open+scan with NO mid-scan client allocation | isolation — the manual scan stays clean |
| `q1.ml8` | tail ×1 → non-tail ×1 | single-tail poison — does ONE tail consumption poison the heap? |
| `e1.ml8` | kernel-free Dir-like churn (Bytes.create + String.of_bytes + tuple cons), tail ×2 | discriminator — corruption here would put the defect in pure codegen/RC, no syscalls |
| `e2.ml8` | as e1 but with `List.rev` per listing | discriminator variant (reversed spine) |
| `e3.ml8` | pure-ml8 + a 280-byte block held across the build + a mid-build syscall (`kernel_version`), tail ×2 | adds the Dir-struct-sized resident block and a syscall to the kernel-free shape |
