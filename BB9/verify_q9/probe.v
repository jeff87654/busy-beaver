(** probe.v : the Q9 statements of q9/Q9Statement.v, their assumptions, and the definitions they use. *)
From BB8 Require Import Individual92.
From Q9 Require Import Q9Defs Q9AbsMath Q9AbsEpoch Q9Bound2 Q9Statement.

Print Assumptions q9_table.
Print Assumptions q9_halts.
Print Assumptions q9_halting_config.
Print Assumptions q9_score.
Print Assumptions q9_score_arrow.
Print Assumptions q9_score_graham64.
Print Assumptions q9_score_graham333.
Check q9_table.
Check q9_halts.
Check q9_halting_config.
Check q9_score.
Check q9_score_arrow.
Check q9_score_graham64.
Check q9_score_graham333.
Print tm.
Print ones. Print count1. Print sym_val.
Print iter. Print f. Print f_omega. Print f_omega1.
Print arrow. Print graham.
Print c0. Print tape0.
Print q9_string. Print parse_slot.
