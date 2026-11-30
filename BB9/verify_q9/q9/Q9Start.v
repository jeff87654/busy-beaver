From Q9 Require Import Q9Defs.
From BB8 Require Import Individual92.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.

Lemma start_ok : rule_start.
Proof. unfold rule_start, blk, rblocks. simpl. execute. Qed.
