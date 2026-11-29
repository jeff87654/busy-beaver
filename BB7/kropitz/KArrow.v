(** * KArrow.v : W0 = G 1 (G 1 0) = 2^^^4 - 4 (Knuth arrows; arrow from BB7/verify/Defs.v). *)
From Coq Require Import Lia PeanoNat.
From BB7 Require Import Defs KFun.   (* arrow from Defs.v *)
Local Open Scope nat_scope.

Lemma arrow1_pow : forall b, arrow 1 2 b = 2 ^ b.
Proof.
  induction b; [reflexivity |].
  change (arrow 1 2 (S b)) with (2 * arrow 1 2 b). rewrite IHb. rewrite Nat.pow_succ_r'. reflexivity.
Qed.

Lemma arrow2_S : forall b, arrow 2 2 (S b) = 2 ^ (arrow 2 2 b).
Proof. intros. change (arrow 2 2 (S b)) with (arrow 1 2 (arrow 2 2 b)). apply arrow1_pow. Qed.

Lemma iter_g0_pow : forall k, iter k g0 0 + 4 = 2 ^ (k + 2).
Proof.
  induction k; [reflexivity |].
  change (iter (S k) g0 0) with (g0 (iter k g0 0)). unfold g0 at 1.
  replace (S k + 2) with (S (k + 2)) by lia. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma G0_pow : forall w, G 0 w + 4 = 2 ^ (w + 4).
Proof. intros. rewrite G_0, iter_g0_pow. replace (w + 2 + 2) with (w + 4) by lia. reflexivity. Qed.

Lemma iter_G0 : forall k, iter (S k) (G 0) 0 + 4 = arrow 2 2 (k + 3).
Proof.
  induction k.
  - change (iter 1 (G 0) 0) with (G 0 0). rewrite G0_pow. reflexivity.
  - change (iter (S (S k)) (G 0) 0) with (G 0 (iter (S k) (G 0) 0)).
    rewrite G0_pow. replace (S k + 3) with (S (k + 3)) by lia. rewrite arrow2_S.
    apply (f_equal (Nat.pow 2)). exact IHk.
Qed.

Lemma G1_arrow : forall w, G 1 w + 4 = arrow 2 2 (w + 4).
Proof.
  intros. rewrite G_S. replace (w + 2) with (S (w + 1)) by lia. rewrite iter_G0. replace (w + 1 + 3) with (w + 4) by lia.
  reflexivity.
Qed.

Lemma arrow_S_S : forall k a b, arrow (S k) a (S b) = arrow k a (arrow (S k) a b).
Proof. reflexivity. Qed.

Lemma arrow_S_0 : forall k a, arrow (S k) a 0 = 1.
Proof. reflexivity. Qed.

Lemma arrow221 : arrow 2 2 1 = 2.
Proof. rewrite (arrow_S_S 1 2 0), (arrow_S_0 1 2), arrow1_pow. reflexivity. Qed.

Lemma arrow222 : arrow 2 2 2 = 4.
Proof. rewrite (arrow_S_S 1 2 1), arrow221, arrow1_pow. reflexivity. Qed.

Lemma arrow324 : arrow 3 2 4 = arrow 2 2 (arrow 2 2 4).
Proof.
  rewrite (arrow_S_S 2 2 3), (arrow_S_S 2 2 2), (arrow_S_S 2 2 1), (arrow_S_S 2 2 0), (arrow_S_0 2 2).
  rewrite arrow221, arrow222. reflexivity.
Qed.

(** W0 + 4 = 2↑↑↑4 = 2↑↑65536. *)
Theorem W0_arrow : W0 + 4 = arrow 3 2 4.
Proof.
  rewrite arrow324.
  assert (E1 : G 1 0 + 4 = arrow 2 2 4) by exact (G1_arrow 0).
  change W0 with (G 1 (G 1 0)). rewrite G1_arrow. apply (f_equal (arrow 2 2)). exact E1.
Qed.
