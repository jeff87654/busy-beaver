(** Probe for FGH_Fk.v (coqc -Q . BB8 probe_fk.v): the Knuth-arrow functions F_k against f_(omega+k). *)

From BB8 Require Ord KnuthFGH FGH_Fk.

Print FGH_Fk.F.
Print FGH_Fk.Fk.
Print FGH_Fk.wk.

Check FGH_Fk.FGH_le_Fk.
Check FGH_Fk.iter_FGH_le_Fk.

Print Assumptions FGH_Fk.FGH_le_Fk.
Print Assumptions FGH_Fk.iter_FGH_le_Fk.
