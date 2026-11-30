(** * Q9 = 1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ : shared interface *)

(** This file fixes the machine, the block encoding and the exact statements of the local block rules.
    Two developments build on it and must not change it:
      - Q9Rules*.v proves every [rule_*] proposition below for [tm] (TM level, busycoq tactics);
      - Q9Abstract*.v proves halting and the score from the rule propositions (taken as hypotheses).
    2026-11-29.  The analysis is in the write-up ../../1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ.md. *)

From BB8 Require Import Individual92.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".

(* machine: 1RC1RA_1RA0RG_0RD0LH_0LE0LD_0LF1LE_1RB1LF_0LD0RA_1LG0LI_1LH1RZ *)
Definition tm : TM := fun '(q, s) =>
  match q, s with
  | A, 0 => Some (1, R, C)  | A, 1 => Some (1, R, A)
  | B, 0 => Some (1, R, A)  | B, 1 => Some (0, R, G)
  | C, 0 => Some (0, R, D)  | C, 1 => Some (0, L, H)
  | D, 0 => Some (0, L, E)  | D, 1 => Some (0, L, D)
  | E, 0 => Some (0, L, F)  | E, 1 => Some (1, L, E)
  | F, 0 => Some (1, R, B)  | F, 1 => Some (1, L, F)
  | G, 0 => Some (0, L, D)  | G, 1 => Some (0, R, A)
  | H, 0 => Some (1, L, G)  | H, 1 => Some (0, L, I)
  | I, 0 => Some (1, L, H)  | I, 1 => None
  end.

Notation "c --> c'" := (c -[ tm ]-> c')   (at level 40).
Notation "c -->* c'" := (c -[ tm ]->* c') (at level 40).
Notation "c -->+ c'" := (c -[ tm ]->+ c') (at level 40).

(** ** Block encoding

    A block list [x :: bs] stands for the moment
      0^inf 1 1 1 A> 0 0 1^x 00 1^b1 00 1^b2 ... 00 1^bn 0^inf
    (head on the first 0 right of the three 1s, state A).  Blocks are separated by exactly two 0s; a block of
    size 0 is allowed (so 0^4 between two blocks is one empty block).  The tape ends blank after the last block. *)

Fixpoint rblocks (bs : list nat) : side :=
  match bs with
  | [] => const 0
  | b :: bs' => 0 >> 0 >> [1]^^b *> rblocks bs'
  end.

Definition blk (l : list nat) : Q * tape :=
  match l with
  | [] => (1 >> 1 >> 1 >> const 0) {{A}}> (0 >> 0 >> const 0)
  | x :: bs => (1 >> 1 >> 1 >> const 0) {{A}}> (0 >> 0 >> [1]^^x *> rblocks bs)
  end.

(** Note: [blk []] and [blk [0]] are the same tape. *)

(** Halting moment used by [rule_H] (see there). *)
Definition halt_cfg (x d : nat) (R : list nat) : Q * tape :=
  (0 >> 0 >> 1 >> const 0) {{I}}> (1 >> 0 >> 0 >> 1 >> 0 >> 0 >> [1]^^(3 * x + 8) *> rblocks (d :: R)).


Local Open Scope nat_scope.

(** ** Local block rules (each first checked by literal simulation on parameter grids, then proved in Q9Rules.v) *)

(** R0 = U(i): with i empty blocks in front of a block of size >= 2.
    i = 0: [x, d+2, R] -> [3x+6, d, R];  i >= 1: [x, 0^i, d+2, R] -> [2^i, 3x+6-2i, d, R].
    (Literal simulation fails only for x < i/2 + 1; the hypothesis i <= x is enough.) *)
Definition rule_R0 : Prop := forall i x d R, i <= x ->
  blk (x :: repeat 0 i ++ (d + 2) :: R) -->+ blk (repeat 2 i ++ (3 * x + 6 - 2 * i) :: d :: R).

(** R1: [x, 1, 0, d+2, R] -> [8, 3x+4, d, R]  (all x). *)
Definition rule_R1 : Prop := forall x d R,
  blk (x :: 1 :: 0 :: (d + 2) :: R) -->+ blk (8 :: (3 * x + 4) :: d :: R).

(** R2: [x, 0, 1, 0, d+2, R] -> [2, 14, 3x+2, d, R]  (x >= 1). *)
Definition rule_R2 : Prop := forall x d R, 1 <= x ->
  blk (x :: 0 :: 1 :: 0 :: (d + 2) :: R) -->+ blk (2 :: 14 :: (3 * x + 2) :: d :: R).

(** K2: [x, 0, 0, 1, 0, d+2, R] -> [13, 1, 0, 3x+2, d, R]  (x >= 1). *)
Definition rule_K2 : Prop := forall x d R, 1 <= x ->
  blk (x :: 0 :: 0 :: 1 :: 0 :: (d + 2) :: R) -->+ blk (13 :: 1 :: 0 :: (3 * x + 2) :: d :: R).

(** R3: [x, 0^k, 1, 0, d+2, R] -> [13, 0, 2^(k-3), 3, 0, 3x+6-2k, d, R]  (k >= 3, x >= k). *)
Definition rule_R3 : Prop := forall k x d R, 3 <= k -> k <= x ->
  blk (x :: repeat 0 k ++ 1 :: 0 :: (d + 2) :: R) -->+
  blk (13 :: 0 :: repeat 2 (k - 3) ++ 3 :: 0 :: (3 * x + 6 - 2 * k) :: d :: R).

(** X1: [x, 1, d+4, R] -> [9x+26, d, R]  (all x). *)
Definition rule_X1 : Prop := forall x d R,
  blk (x :: 1 :: (d + 4) :: R) -->+ blk ((9 * x + 26) :: d :: R).

(** T: terminal rebuild.  [2y, 0^k, 1] (blank after) -> [13, 0, 2^(k-3), 3, 0, 2^(3y+1-k), 1]
    (k >= 3, k <= 3y). *)
Definition rule_T : Prop := forall k y, 3 <= k -> k <= 3 * y ->
  blk ((2 * y) :: repeat 0 k ++ [1]) -->+
  blk (13 :: 0 :: repeat 2 (k - 3) ++ 3 :: 0 :: repeat 2 (3 * y + 1 - k) ++ [1]).

(** H: [x, 1, 1, 0, d+2, R] halts.  Literal halting moment (state I reading 1, then 1RZ = None):
      0^inf 1 0 0 [I on 1] 0 0 1 0 0 1^(3x+8) 00 1^d 00 (blocks of R) 0^inf
    so the number of 1s at the halt is 3x + 11 + d + sum R (the final 1RZ writes 1 over a 1). *)
Definition rule_H : Prop := forall x d R,
  blk (x :: 1 :: 1 :: 0 :: (d + 2) :: R) -->* halt_cfg x d R.

(** Start: from the blank tape the machine reaches [8, 0, 2, 2, 2, 1] (step 539). *)
Definition rule_start : Prop := c0 -->* blk [8; 0; 2; 2; 2; 1].

Definition all_rules : Prop :=
  rule_R0 /\ rule_R1 /\ rule_R2 /\ rule_K2 /\ rule_R3 /\ rule_X1 /\ rule_T /\ rule_H /\ rule_start.

(** [halt_cfg] is halted. *)
Lemma halt_cfg_halted : forall x d R, halted tm (halt_cfg x d R).
Proof. intros. unfold halt_cfg, halted. reflexivity. Qed.
