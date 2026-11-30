# Coq proofs for `1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ` (Q9)

A Coq development on top of [busycoq](https://github.com/meithecatte/busycoq) (commit `bd2e36f`, Coq 8.20.1). No
axioms: `probe.v` reports "Closed under the global context" for all seven theorems. The write-up is
[`../1RC1RA_..._1LG0LI_1LH1RZ.md`](../1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ.md).

**To check the claims, read [`q9/Q9Statement.v`](q9/Q9Statement.v)**, with the definitions it uses: `tm` in
[`q9/Q9Defs.v`](q9/Q9Defs.v), `ones`, `count1`, `sym_val` in [`q9/Q9AbsEpoch.v`](q9/Q9AbsEpoch.v), `iter`, `f`,
`f_omega`, `f_omega1` in [`q9/Q9AbsMath.v`](q9/Q9AbsMath.v), `arrow`, `graham` in [`q9/Q9Bound2.v`](q9/Q9Bound2.v),
and busycoq's `TM.v` (`halts`, `halted`, `c0`, `-->*`). `probe.log` prints all of these.

| theorem | statement |
|---|---|
| `q9_table` | `String.length q9_string = 62 /\ forall q s, tm (q, s) = parse_slot q9_string (st_idx q) (sym_idx s)`, with `q9_string = "1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH---"` |
| `q9_halts` | `halts tm c0` |
| `q9_halting_config` | `exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ graham (arrow 3 3 3) < N` |
| `q9_score` | `forall c N, c0 -->* c -> halted tm c -> ones c N -> f_omega1 (f 4 (f 3 (f 2 8))) < N` |
| `q9_score_arrow` | `forall c N, ... -> f_omega1 (arrow 3 3 3) < N` |
| `q9_score_graham64` | `forall c N, ... -> graham 64 < N` |
| `q9_score_graham333` | `forall c N, ... -> graham (arrow 3 3 3) < N` |

## Reviewing the statements

- **The machine.** `q9_table` checks `tm` against the machine string, slot by slot. In the string the halt I1 is
  `---` (undefined, `None`); in bbchallenge notation it is `1RZ`.
- **The score.** `ones c N` says that c's tape is finitely many cells (L left of the head, s under it, R right of it)
  followed by blanks on both sides, and N is the number of 1s among them. Since the machine halts in state I reading
  a 1, N is σ, whatever the halting transition writes. `q9_halting_config` shows that such a c exists, so the
  universal statements are not vacuous; the halting configuration and its count are unique (`halted_unique`,
  `ones_unique` in `Q9Statement.v`).
- **The numbers.** `f 0 = S`, `f (k+1) n = (f k)^n (n)`, `f_omega n = f n n`, `f_omega1 n = f_omega^n (n)`: the
  standard fast-growing hierarchy (the same text as `../../BB8/verify_m8/Defs.v`, where `f_omega1` is called
  `f_w1`; `iter` here is polymorphic). `arrow 0 a b = a * b`, `arrow (n+1) a b = (arrow n a)^b (1)`, so
  `arrow n a b` is a↑^n b and `arrow 3 3 3` is 3↑↑↑3. `graham 0 = 4`, `graham (n+1) = arrow (graham n) 3 3`, so
  `graham 1` = 3↑↑↑↑3 and `graham 64` is Graham's number.
- **No hypotheses.** The abstract part of the proof takes the local rules (`all_rules` in `Q9Defs.v`) as a
  hypothesis; `Q9Statement.v` discharges it with `Q9Rules.all_rules_ok`, so the theorems above have none (see their
  types in `probe.log`).

## Files

| file | content |
|---|---|
| `lib/BB92.v`, `lib/Individual92.v` | busycoq for 9 states, byte-identical to `../verify_c04/lib/` (logical path `BB8`, as there; CI checks the copies) |
| `q9/Q9Defs.v` | the table `tm`, the block encoding `blk`, the halting configuration `halt_cfg`, and the nine local rules as propositions (`rule_R0` ... `rule_start`, `all_rules`) |
| `q9/Q9Start.v` | `start_ok`: the first 539 steps, executed |
| `q9/Q9Lem.v` | tape-level lemmas: crossings of runs of 1s, the tripling loop behind R0, and the pieces shared by the rules |
| `q9/Q9Rules.v` | `all_rules_ok : all_rules` |
| `q9/Q9AbsMath.v` | `iter`, `f`, `f_omega`, `f_omega1`; the consumption functions `Gq`, `Hq` (sealed behind a `Qed` existence proof, so their closed values are never unfolded) and their growth |
| `q9/Q9AbsClear.v` | consumption from rule R0: `Gok`, `Clear`, `Clear_top` |
| `q9/Q9AbsEpoch.v` | `ones`; S-rounds and the three endings of an epoch (`S_round`, `S_rounds`, `End0`, `End1`, `End2`) |
| `q9/Q9Abstract.v` | epochs, the 3-adic descent (`Descent`), the first three epochs, the start; `q9_halts_from_rules`, `q9_score_from_rules` |
| `q9/Q9Bound2.v` | `arrow`, `graham`; Gq k ≥ f_(k+1); `q9_score2_from_rules`, `q9_score_arrow_from_rules`, `q9_score_graham_from_rules`, `q9_score_graham333_from_rules` |
| `q9/Q9Statement.v` | the table check, uniqueness of the halting configuration and of its count, the statements |
| `probe.v`, `probe.log` | the statements' types, the definitions they use and `Print Assumptions` |
| `check.py` | builds everything and checks the probe |
| `sha256.txt` | SHA-256 of the sources |

## Check it

    BUSYCOQ=/path/to/busycoq/verify python3 check.py -j 4

busycoq's `Individual.vo` and `Flip.vo` must be built (as in the CI job `bb9-q9`). The script compiles the 12 files
in dependency stages (files of one stage in parallel), runs the probe, requires seven theorems closed under the
global context, no `Axioms:`, and no Admitted / Axiom / admit / Parameter in the sources, and prints PASS. A local
clean build took 193 s at two files in parallel (sum of file times 217 s; `Q9Abstract.v` 73 s, `Q9Start.v` 48 s, the
others 7 to 14 s each); `probe.log` is from it. In CI (job `bb9-q9`, four at a time) the job takes
about 2.5 minutes (62 s for the build, sum of file times 61 s).
