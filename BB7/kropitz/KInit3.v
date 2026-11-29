(** * KInit3.v : the first 1508 steps of K3 from the blank tape, to  2 5 1^7 15 2  (= Lconf 0 2 [(7, 0)]). *)
From BB7 Require Import Individual72.
From BB7 Require Import KDefs3 K3_base KAbs3 KRun3.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

Lemma init_reach : c0 -->* Lconf 0 2 [((7)%nat, (0)%nat)].
Proof.
  unfold c0, Lconf, Aneg. cbn [stk lpow app Str_app].
  do 1508 step.
  apply evstep_refl'. reflexivity.
Qed.
