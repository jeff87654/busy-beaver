(** * KStatement3.v : the same statements for the tied sibling K3 = 1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA1RZ_0LC1RB
    (F0 = 1RA instead of K1's 1LG).  Same configurations and the same score sigmaK1 as K1 (KStatement.v); the
    run takes fewer steps (the start-up is 1508 steps instead of 1616). *)
From BB7 Require Import Individual72.
From Coq Require Import Lia PeanoNat String Ascii.
From BB7 Require Import KDefs3 Defs Uniq KFun KBound KArrow KMain3 KStatement.
From BB7 Require Import Individual72.
Local Open Scope nat_scope.

Definition k3_string : string := "1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1RA---_0LC1RB".

Theorem k3_table : String.length k3_string = 48 /\
  forall q s, tmK3 (q, s) = parse_slot k3_string (st_idx q) (sym_idx s).
Proof. split; [reflexivity |]. intros q s. destruct q, s; reflexivity. Qed.

Theorem k3_halts : halts tmK3 c0.
Proof. exact K3_halts. Qed.

Theorem k3_halting_config : exists c, c0 -[ tmK3 ]->* c /\ halted tmK3 c /\ ones c sigmaK1.
Proof. exact K3_halting_config. Qed.

Theorem k3_score : forall c N, c0 -[ tmK3 ]->* c -> halted tmK3 c -> ones c N -> N = sigmaK1.
Proof. exact K3_score. Qed.

Theorem k3_fgh : forall c N, c0 -[ tmK3 ]->* c -> halted tmK3 c -> ones c N ->
  fin_fgh (fin_fgh (arrow 3 2 4) (arrow 3 2 4)) (fin_fgh (arrow 3 2 4) (arrow 3 2 4)) < N /\ W0 + 4 = arrow 3 2 4.
Proof.
  intros c N H1 H2 H3. rewrite (k3_score c N H1 H2 H3). rewrite <- W0_arrow.
  split; [pose proof fgh4_le_Xh; unfold sigmaK1; lia | reflexivity].
Qed.

Theorem k3_beats_champ231 : forall c N, c0 -[ tmK3 ]->* c -> halted tmK3 c -> ones c N -> 2 * W 20 5 + 7 < N.
Proof. intros c N H1 H2 H3. rewrite (k3_score c N H1 H2 H3). exact beats_champ231. Qed.
