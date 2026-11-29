(** * KStatement2.v : the same statements for the tied sibling K2 = 1RB0LC_1LC1RA_1RE0LD_0RB0LG_0RF0RC_1LA1RZ_0LC1RB
    (E0 = 0RF, F0 = 1LA instead of 1RF, 1LG).  The configurations of K1 with a 0 left of the head; the run
    is step-identical to K1 and the score is sigmaK2 = sigmaK1 - 1 = 27 + 8 Xh + 2 A2. *)
From BB7 Require Import Individual72.
From Coq Require Import Lia PeanoNat String Ascii.
From BB7 Require Import KDefs2 Defs Uniq KFun KBound KArrow KMain2 KStatement.
From BB7 Require Import Individual72.
Local Open Scope nat_scope.

Definition k2_string : string := "1RB0LC_1LC1RA_1RE0LD_0RB0LG_0RF0RC_1LA---_0LC1RB".

Theorem k2_table : String.length k2_string = 48 /\
  forall q s, tmK2 (q, s) = parse_slot k2_string (st_idx q) (sym_idx s).
Proof. split; [reflexivity |]. intros q s. destruct q, s; reflexivity. Qed.

Theorem k2_halts : halts tmK2 c0.
Proof. exact K2_halts. Qed.

Theorem k2_halting_config : exists c, c0 -[ tmK2 ]->* c /\ halted tmK2 c /\ ones c sigmaK2.
Proof. exact K2_halting_config. Qed.

Theorem k2_score : forall c N, c0 -[ tmK2 ]->* c -> halted tmK2 c -> ones c N -> N = sigmaK2.
Proof. exact K2_score. Qed.

Theorem k2_fgh : forall c N, c0 -[ tmK2 ]->* c -> halted tmK2 c -> ones c N ->
  fin_fgh (fin_fgh (arrow 3 2 4) (arrow 3 2 4)) (fin_fgh (arrow 3 2 4) (arrow 3 2 4)) < N /\ W0 + 4 = arrow 3 2 4.
Proof.
  intros c N H1 H2 H3. rewrite (k2_score c N H1 H2 H3). rewrite <- W0_arrow.
  split; [pose proof fgh4_le_Xh; unfold sigmaK2; lia | reflexivity].
Qed.

Theorem k2_beats_champ231 : forall c N, c0 -[ tmK2 ]->* c -> halted tmK2 c -> ones c N -> 2 * W 20 5 + 7 < N.
Proof. intros c N H1 H2 H3. rewrite (k2_score c N H1 H2 H3). pose proof champ231_lt_Xh. unfold sigmaK2. lia. Qed.
