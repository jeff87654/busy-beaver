(** Probe for FGH_BB83.v (run after compile_clean.sh, in this directory:
      coqc -Q $BUSYCOQ BusyCoq -Q . BB8 -Q ../BB83/verify TM83 probe83.v).
    Prints the definitions and statements and checks that the theorems use no axioms. *)

From BB8 Require Ord KnuthFGH FGH_Fk FGH_BB83.
From TM83 Require BB83_score BB83_run.

Print TM83.BB83_run.sigma.
Print TM83.BB83_score.f_omega.
Print TM83.BB83_score.f_omega1.

Check FGH_BB83.bb83_fgh.

Print Assumptions FGH_BB83.bb83_fgh.
