# BB(7, 3)

## Current entry: loader3229's machine (Coq proof by Hunyuan Hy4, contributed by loader3229)

```
2RD1LE2RA_0LE2LE2RB_1RF1RC2RB_0RC0LG1LD_1RC2LE1LG_1RG0LA1RZ_1LD2RA2LG
```

Found by loader3229 on 2026-11-17. Halts from the blank tape (F2 = `1RZ`, written over a 2). Machine-checked,
axiom-free, for σ the number of nonzero cells after the halting write:

    σ = 2·mfin + 5,   mfin = round^12(1)                    (bb73_main)
    F_1(11) < σ,   F_1(n) = F^n(n),  F(n) = 2 ↑^(n+1) (n + 3)   (fomega1_lt_sigma)

with F = `f_omega` and F_1 = `f_omega1` of the files (Knuth-arrow functions, not the FGH's f_ω and f_(ω+1)). In the
fast-growing hierarchy (standard `Ord.v`, [`../FGH/`](../FGH/README.md), `bb73_fgh`): f_(ω+1)(11) < σ.

The run is a `B(k,n,m)` Ackermann descent in the style of Ligocki's analysis of the BB(3,4) champion (configurations
`B(k,n,m)` and the `g` hierarchy), followed by a 12-round tail automaton that iterates the descent at ever larger levels. The bbchallenge wiki's
Champions page (read 2026-11-29) leaves its BB(7,3) row empty; its BB(6,3) row lists a machine by roromachine14 with a
runtime above f_(ω+1)(10↑↑↑5), not independently verified, which would give a larger bound for BB(7,3) and is not
compared here. Not yet reviewed by the bbchallenge community.

- [`2RD1LE2RA_0LE2LE2RB_1RF1RC2RB_0RC0LG1LD_1RC2LE1LG_1RG0LA1RZ_1LD2RA2LG.md`](2RD1LE2RA_0LE2LE2RB_1RF1RC2RB_0RC0LG1LD_1RC2LE1LG_1RG0LA1RZ_1LD2RA2LG.md):
  the write-up.
- [`verify/`](verify/): the Coq proofs (busycoq `bd2e36f`, Coq 8.20.1). Built and probed in CI (job `bb73`), which
  requires 11 closed `Print Assumptions` reports; the FGH statement is in CI job `fgh`.
- [`tools/`](tools/): a simulator (`tm_sim.py`, `tm_lib.py`), a rule checker on small instances
  (`verify_rules_stream.py`, `trace_stream.py`, `phase_trace.py`), the generator of `verify/BB73_start.v`
  (`gen_start_chunks.py`) and a project scaffold (`init_tm_project.py`); not part of the proof.

Machine by **loader3229**; Coq proof by **Hunyuan Hy4** (an AI model), contributed by loader3229 (#72); reviewed,
re-built and packaged here (FGH statement, CI job, documentation).

## The main results

| theorem | file | statement |
| --- | --- | --- |
| `bb73_halts` | `BB73_run.v` | `halts tm c0`: the machine halts from the blank tape |
| `reaches_final` | `BB73_run.v` | `c0 -->* c_final`, where `c_final` is state F reading the final 2 after `1^(2*mfin+4)` |
| `final_halted` | `BB73_run.v` | `halted tm c_final`: the configuration with `F2 = 1RZ` |
| `final_cells_count`, `final_cells_all_nonblank` | `BB73_run.v` | the tape after the halting write has `sigma = 2 * mfin + 5` nonzero cells |
| `fomega1_lt_sigma` | `BB73_score.v` | `f_omega1 11 < sigma`, i.e. F_1(11) < σ |
| `bb73_main` | `BB73_score.v` | all of the above, with `sigma = 2 * mfin + 5` |
| `B_rule` | `BB73_rules.v` | `B(k,n,m) r -->* B(k,0,g_(k-1)^n(m)) r`: the BB(3,4)-style main rule |
| `rule2`, `rule3`, `halt_from_B` | `BB73_rules.v` | the tail rules |
| `g_closed` | `BB73_score.v` | `2 g_(k+1)(m) + 4 = 2 ↑^k (2m+4)` |
| `FGH_BB73.bb73_fgh` | [`../FGH/FGH_BB73.v`](../FGH/FGH_BB73.v) | `FGH (osucc omega) 11 < sigma`, i.e. f_(ω+1)(11) < σ |

`sigma = 2*mfin+5`, where

    mfin = round^12(1)
    round m = desc (2m+2) (g_(2m+2)(0))

is the parameter produced by the twelve rounds of the tail automaton.

**No large number is ever evaluated.** `mfin` is sealed behind a `sig`; `round` and `f_omega` become opaque before
the iteration argument; and every Knuth expression is manipulated by rewriting only.

## Build

    cd verify
    BUSYCOQ=/path/to/busycoq/verify ./compile_clean.sh

Needs Coq 8.20.1 and a busycoq checkout at commit `bd2e36f` (its `verify/` directory, with `Individual.vo` built).
The script compiles `BB73.v`, `Individual73.v`, `BB73_rules.v`, `BB73_start.v`, `BB73_run.v`, `BB73_score.v` and then
`probe.v` (about a minute and a half). See [verify/README.md](verify/README.md).
