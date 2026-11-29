(** * KAbs2.v (K2: the cell left of the head is 0 instead of 1; otherwise KAbs.v) : the list configurations of K1 and the machine-level rules on them.

    A configuration at an "RF moment" (head on the blank right of the word, state F):
      2 (5+4h) 1^a1 (5+4 j1) 1^a2 ... (5+4 j_{m-1}) 1^am 3 2
    (1^a = a single ones separated by single zeros; the run 5+4j is a separator of weight j;
    the sentinel "2" with the run 5+4h is the left end).  The last item may be "-1": then the end is the
    single run 4j+7 (Aneg).  [stk] lists (item, weight of the separator to its left), nearest to the head first.
    The rules (proved from the generated lemmas of K_*.v):
      PQ     [.., y+4, j, N]       -> [.., y, 0, 2N+9, T_j]
      carry  [.., x, i, 3, j, N]   -> [.., x, i+1, 2N+9, T_j]
      halt   [.., x, i, 1, j+1, N] -> halted
      rebuild  2 (5+4h) 1^A 3 2    -> 2 5 1^(9+2h) (4A+7) 2
    where T_0 = nothing and T_(j+1) = (separator of weight j, item -1). *)
From BB7 Require Import Individual72.
From BB7 Require Import K2_base K2_PQa K2_Ca K2_PQc K2_YR K2_PQb_in K2_PQb_yz K2_Cb_yz K2_RB_in K2_Hb.
From Coq Require Import Lia PeanoNat List.
Import ListNotations.
Set Default Goal Selector "!".

Fixpoint stk (l : list (nat * nat)) : side :=
  match l with
  | [] => 1 >> 1 >> const 0
  | (a, j) :: t => [1;0]^^a *> 1 >> 1 >> 1 >> 1 >> 1 >> [1;1;1;1]^^j *> 0 >> stk t
  end.

Definition Aconf (l : list (nat * nat)) : Q * tape :=
  (0 >> 1 >> 0 >> 1 >> 1 >> 1 >> 0 >> stk l) {{F}}> const 0.

Definition Aneg (j : nat) (l : list (nat * nat)) : Q * tape :=
  (0 >> 1 >> 0 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> [1;1;1;1]^^j *> 0 >> stk l) {{F}}> const 0.

Lemma lpow_add_l : forall (xs : list Sym) a b s, xs^^(a + b) *> s = xs^^a *> xs^^b *> s.
Proof. intros. rewrite lpow_add, Str_app_assoc. reflexivity. Qed.

Ltac canon := unfold Aconf, Aneg; cbn [stk]; repeat rewrite lpow_add_l; cbn [lpow app Str_app].

(** ** Direct rules (weight 0) *)
Lemma PQa_A : forall n v k t,
  Aconf (((1 + n)%nat, (0)%nat) :: ((5 + v)%nat, (k)%nat) :: t) -->* Aconf (((11 + 2 * n)%nat, (0)%nat) :: ((1 + v)%nat, (k)%nat) :: t).
Proof. intros. canon. apply PQa. Qed.

Lemma PQc_A : forall v k t, Aneg 0 (((5 + v)%nat, (k)%nat) :: t) -->* Aconf (((7)%nat, (0)%nat) :: ((1 + v)%nat, (k)%nat) :: t).
Proof. intros. canon. apply PQc. Qed.

Lemma Ca_A : forall n i t, Aconf (((1 + n)%nat, (0)%nat) :: ((3)%nat, (i)%nat) :: t) -->* Aconf (((11 + 2 * n)%nat, (1 + i)%nat) :: t).
Proof. intros. canon. apply Ca. Qed.

Lemma Cc_A : forall i t, Aneg 0 (((3)%nat, (i)%nat) :: t) -->* Aconf (((7)%nat, (1 + i)%nat) :: t).
Proof. intros. canon. apply Cc. Qed.

(** ** The two inner families of the weight >= 1 rules *)
Definition Ycfg (k u : nat) (yl r : side) : Q * tape :=
  (0 >> 1 >> 0 >> 1 >> 1 >> 0 >> [1;0;1;0]^^k *> 1 >> 1 >> 1 >> yl) {{F}}>
  (0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> [0;1;0;1]^^u *> 0 >> 0 >> 0 >> 0 >> r).

Definition Zcfg (z : nat) (zl zr : side) : Q * tape :=
  (0 >> 1 >> 0 >> 1 >> 1 >> 1 >> [1;1]^^z *> zl) {{F}}> (0 >> zr).

Lemma Yit : forall K u l r, Ycfg K u l r -->* Ycfg 0 u l ([1;0;1;0]^^K *> r).
Proof.
  induction K; intros.
  - apply evstep_refl'. reflexivity.
  - eapply evstep_trans; [exact (YR K u l r) |].
    eapply evstep_trans; [exact (IHK u l (1 >> 0 >> 1 >> 0 >> r)) |].
    apply evstep_refl'. unfold Ycfg.
    change (1 >> 0 >> 1 >> 0 >> r) with ([1;0;1;0] *> r).
    rewrite lpow_shift'. reflexivity.
Qed.

Lemma Zit : forall s z l r, Zcfg z l ([1;0]^^s *> r) -->* Zcfg (s + z) l r.
Proof.
  induction s; intros.
  - apply evstep_refl'. reflexivity.
  - eapply evstep_trans; [exact (ZR z l ([1;0]^^s *> r)) |].
    replace (S s + z) with (s + S z) by lia. exact (IHs (S z) l r).
Qed.

Lemma lpow_1010_2 : forall j (s : side), [1;0;1;0]^^j *> s = [1;0]^^(j + j) *> s.
Proof. intros. rewrite lpow_1010, lpow_add_l. reflexivity. Qed.

Lemma ones_2jj : forall j (X : side), [1;1]^^(2 + (j + j) + 0) *> X = 1 >> 1 >> 1 >> 1 >> [1;1;1;1]^^j *> X.
Proof.
  intros. rewrite Nat.add_0_r, lpow_add_l, (lpow_add_l [1;1] j j), lpow_1111. reflexivity.
Qed.

(** ** Weight >= 1 rules *)
Lemma PQb_A : forall n j v k t,
  Aconf (((1 + n)%nat, (1 + j)%nat) :: ((5 + v)%nat, (k)%nat) :: t) -->* Aneg j (((11 + 2 * n)%nat, (0)%nat) :: ((1 + v)%nat, (k)%nat) :: t).
Proof.
  intros. canon.
  eapply evstep_trans; [apply PQb_in |].
  eapply evstep_trans; [exact (Yit (S j) (2 + n) _ _) |].
  eapply evstep_trans; [apply PQb_yz |].
  rewrite lpow_1010_2.
  eapply evstep_trans; [exact (Zit (2 + (j + j)) 0 _ (const 0)) |].
  unfold Zcfg. rewrite ones_2jj. apply evstep_refl'. reflexivity.
Qed.

Lemma PQd_A : forall j v k t, Aneg (1 + j) (((5 + v)%nat, (k)%nat) :: t) -->* Aneg j (((7)%nat, (0)%nat) :: ((1 + v)%nat, (k)%nat) :: t).
Proof.
  intros. canon.
  eapply evstep_trans; [apply PQd_in |].
  eapply evstep_trans; [exact (Yit (S j) 0 _ _) |].
  eapply evstep_trans; [apply PQd_yz |].
  rewrite lpow_1010_2.
  eapply evstep_trans; [exact (Zit (2 + (j + j)) 0 _ (const 0)) |].
  unfold Zcfg. rewrite ones_2jj. apply evstep_refl'. reflexivity.
Qed.

Lemma Cb_A : forall n j i t,
  Aconf (((1 + n)%nat, (1 + j)%nat) :: ((3)%nat, (i)%nat) :: t) -->* Aneg j (((11 + 2 * n)%nat, (1 + i)%nat) :: t).
Proof.
  intros. canon.
  eapply evstep_trans; [apply Cb_in |].
  eapply evstep_trans; [exact (Yit (S j) (2 + n) _ _) |].
  eapply evstep_trans; [apply Cb_yz |].
  rewrite lpow_1010_2.
  eapply evstep_trans; [exact (Zit (2 + (j + j)) 0 _ (const 0)) |].
  unfold Zcfg. rewrite ones_2jj. apply evstep_refl'. reflexivity.
Qed.

Lemma Cd_A : forall j i t, Aneg (1 + j) (((3)%nat, (i)%nat) :: t) -->* Aneg j (((7)%nat, (1 + i)%nat) :: t).
Proof.
  intros. canon.
  eapply evstep_trans; [apply Cd_in |].
  eapply evstep_trans; [exact (Yit (S j) 0 _ _) |].
  eapply evstep_trans; [apply Cd_yz |].
  rewrite lpow_1010_2.
  eapply evstep_trans; [exact (Zit (2 + (j + j)) 0 _ (const 0)) |].
  unfold Zcfg. rewrite ones_2jj. apply evstep_refl'. reflexivity.
Qed.

Lemma ones_4a : forall a (X : side),
  [1;1]^^(4 + (a + a) + 0) *> X = 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> [1;1;1;1]^^a *> X.
Proof.
  intros. rewrite Nat.add_0_r, lpow_add_l, (lpow_add_l [1;1] a a), lpow_1111. reflexivity.
Qed.

Lemma RB_A : forall a h, Aconf [((1 + a)%nat, (h)%nat)] -->* Aneg (1 + a) [((9 + 2 * h)%nat, (0)%nat)].
Proof.
  intros. canon.
  eapply evstep_trans; [apply RB_in |].
  eapply evstep_trans; [exact (Yit h (2 + a) _ _) |].
  eapply evstep_trans; [apply RB_y1z |].
  eapply evstep_trans; [exact (Zit (6 + 2 * a) 0 _ _) |].
  rewrite Nat.add_0_r.
  eapply evstep_trans; [apply RB_zy |].
  eapply evstep_trans; [exact (Yit (2 + a) (1 + h) _ _) |].
  eapply evstep_trans; [apply RB_y2z |].
  rewrite lpow_1010_2.
  eapply evstep_trans; [exact (Zit (4 + (a + a)) 0 _ (const 0)) |].
  unfold Zcfg. rewrite ones_4a. apply evstep_refl'. reflexivity.
Qed.

(** ** The halting configuration *)
Definition Hcfg (n j i : nat) (t : list (nat * nat)) : Q * tape :=
  (0 >> 1 >> 0 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> 1 >> [1;1;1;1]^^n *> 0 >> 1 >> [0;1;0;1]^^i *> 1 >> stk t) {{F}}> (1 >> 0 >> 1 >> 0 >> 1 >> 0 >> 1 >> 0 >> [1;0;1;0]^^j *> const 0).

Lemma Hb_A : forall n j i t, Aconf (((1 + n)%nat, (1 + j)%nat) :: ((1)%nat, (i)%nat) :: t) -->* Hcfg n j i t.
Proof. intros. canon. apply Hb. Qed.

Lemma Hcfg_halted : forall n j i t, halted tm (Hcfg n j i t).
Proof. intros. unfold Hcfg, halted. reflexivity. Qed.
