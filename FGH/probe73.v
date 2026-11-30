(** Probe for FGH_BB73.v (run after compile_clean.sh, in this directory:
      coqc -Q $BUSYCOQ BusyCoq -Q . BB8 -Q ../BB73/verify TM73 probe73.v).
    Prints the definitions and statements and checks that the theorems use no axioms. *)

From BB8 Require Ord KnuthFGH FGH_Fk FGH_BB73.
From TM73 Require BB73_score BB73_run.

Print TM73.BB73_run.sigma.
Print TM73.BB73_score.f_omega.
Print TM73.BB73_score.f_omega1.

Check FGH_BB73.bb73_fgh.

Print Assumptions FGH_BB73.bb73_fgh.
