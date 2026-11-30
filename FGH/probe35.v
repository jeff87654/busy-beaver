(** Probe for FGH_BB35.v (run after compile_clean.sh, in this directory:
      coqc -Q $BUSYCOQ BusyCoq -Q . BB8 -Q ../BB35/verify TM35 probe35.v).
    Prints the definitions and statements and checks that the theorems use no axioms. *)

From BB8 Require Ord KnuthFGH FGH_Fk FGH_BB35.
From TM35 Require BB35_score.

Print TM35.BB35_score.sigma.
Print TM35.BB35_score.f_omega.

Check FGH_BB35.bb35_fgh.

Print Assumptions FGH_BB35.bb35_fgh.
