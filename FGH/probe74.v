(** Probe for FGH_BB74.v (run after compile_clean.sh, in this directory:
      coqc -Q $BUSYCOQ BusyCoq -Q . BB8 -Q ../BB74/verify TM74 probe74.v).
    Prints the definitions and statements and checks that the theorems use no axioms. *)

From BB8 Require Ord KnuthFGH FGH_Fk FGH_BB74.
From TM74 Require BB74_score BB74_run.

Print TM74.BB74_run.sigma.
Print TM74.BB74_score.f_omega.
Print TM74.BB74_score.f_omega1.
Print TM74.BB74_score.f_omega2.
Print TM74.BB74_score.f_omega3.

Check FGH_BB74.bb74_fgh.

Print Assumptions FGH_BB74.bb74_fgh.
