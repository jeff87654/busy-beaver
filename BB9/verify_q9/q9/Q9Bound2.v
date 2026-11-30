(** * Q9: sharper score bound (Knuth arrows, Graham's number)

    Gq k dominates f (k+1) (one level more than [G_f] in Q9AbsMath.v), hence N1 >= f 4 (f 3 (f 2 8)).

    Conventions:
      arrow 0 a b = a * b,  arrow (S n) a b = (arrow n a)^b (1),  so arrow 1 a b = a^b,
      arrow (S n) a 0 = 1,  arrow (S n) a (S b) = arrow n a (arrow (S n) a b);   arrow n a b = a ↑^n b.
      graham 0 = 4,  graham (S n) = arrow (graham n) 3 3   (graham 64 = Graham's number).

    Main results (no axioms, from [all_rules]):
      q9_score2_from_rules          : ... ones c N /\ f_omega1 (f 4 (f 3 (f 2 8))) < N
      arrow333_le_M                 : arrow 3 3 3 <= f 4 (f 3 (f 2 8))
      q9_score_arrow_from_rules     : ... ones c N /\ f_omega1 (arrow 3 3 3) < N
      q9_score_graham_from_rules    : ... ones c N /\ graham 64 < N
      q9_score_graham333_from_rules : ... ones c N /\ graham (arrow 3 3 3) < N *)

From Coq Require Import Lia PeanoNat List.
From BB8 Require Import Individual92.
From Q9 Require Import Q9Defs Q9AbsMath Q9AbsClear Q9AbsEpoch Q9Abstract.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.

(** ** Knuth arrows and Graham's sequence *)

Fixpoint arrow (n a b : nat) : nat :=
  match n with
  | O => a * b
  | S n' => iter b (arrow n' a) 1
  end.

Fixpoint graham (n : nat) : nat :=
  match n with
  | O => 4
  | S n' => arrow (graham n') 3 3
  end.

Lemma arrow_S_0 : forall n a, arrow (S n) a 0 = 1.
Proof. reflexivity. Qed.

Lemma arrow_S_S : forall n a b, arrow (S n) a (S b) = arrow n a (arrow (S n) a b).
Proof. reflexivity. Qed.

Lemma arrow_1 : forall a b, arrow 1 a b = a ^ b.
Proof. intros a b. induction b as [| b IH]; [reflexivity |]. rewrite arrow_S_S, IH. simpl. reflexivity. Qed.

(** ** More FGH facts *)

Lemma iter_lin1 : forall g, (forall a, 1 <= a -> a + 1 <= g a) -> forall n x, 1 <= x -> x + n <= iter n g x.
Proof.
  intros g Hg. induction n; intros x Hx; simpl. - lia.
  - specialize (IHn x Hx). specialize (Hg (iter n g x) ltac:(lia)). lia.
Qed.

Lemma f_dbl : forall k n, 1 <= k -> 2 * n <= f k n.
Proof.
  intros k n Hk. destruct n as [| n']. - lia.
  - rewrite <- f1. replace k with ((k - 1) + 1) by lia. apply f_level_mono. lia.
Qed.

Lemma iter_dom2 : forall (g h : nat -> nat) d, (forall a b, a <= b -> g a <= g b) -> (forall a, a <= h a) ->
  (forall X, d <= X -> g X <= h X) -> forall n w X, d <= X -> X <= w -> iter n g X <= iter n h w.
Proof.
  intros g h d Hg Hh Hgh. induction n; intros w X HX Hw; simpl. - exact Hw.
  - specialize (IHn w X HX Hw). pose proof (iter_ge h Hh n w).
    pose proof (Hg _ _ IHn). pose proof (Hgh (iter n h w) ltac:(lia)). lia.
Qed.

(** ** Gq k dominates f (k+1) *)

Lemma Gq_split2_gen : forall k, (forall X, 2 * k <= X -> f (S k) X <= Gq k X) ->
  forall Z, 2 * S k <= Z -> exists v, Gq (S k) Z = Gq k v /\ f (S (S k)) Z <= v.
Proof.
  intros k Hk Z HZ. rewrite Gq_S.
  set (t := (3 * Z + 6 - 2 * S k) / 2).
  pose proof (div2_spec (3 * Z + 6 - 2 * S k)) as Ht. fold t in Ht.
  set (s := t - 1 - Z).
  assert (Et : t = S (Z + s)) by lia.
  rewrite Et. simpl.
  exists (iter (Z + s) (Gq k) (Hq k)). split; [reflexivity |].
  rewrite iter_add. rewrite ?f_S.
  apply (iter_dom2 (f (S k)) (Gq k) (2 * k) (f_mono (S k)) (Gq_id k) Hk); [lia |].
  pose proof (iter_lin 6 (Gq k) (Gq_ge6 k) s (Hq k)). pose proof (Hq_ge k). lia.
Qed.

Lemma G_f1 : forall k X, 2 * k <= X -> f (S k) X <= Gq k X.
Proof.
  induction k; intros X HX.
  - rewrite f1, Gq_0. lia.
  - destruct (Gq_split2_gen k IHk X HX) as [v [E Hv]]. rewrite E.
    pose proof (Gq_id k v). lia.
Qed.

Lemma Gq_split2 : forall k Z, 2 * S k <= Z -> exists v, Gq (S k) Z = Gq k v /\ f (S (S k)) Z <= v.
Proof. intros. apply Gq_split2_gen; [apply G_f1 | assumption]. Qed.

(** ** Start: N1 >= f 4 (f 3 (f 2 8)) *)

Lemma start_terminal2 : all_rules ->
  exists y1 N1, c0 -->* Term (2 * y1) 4 /\ 2 * y1 + 3 = 5 * 3 ^ N1 /\ f 4 (f 3 (f 2 8)) <= N1 /\ 6 <= y1.
Proof.
  intros Hall. pose proof Hall as (HR0 & HR1 & HR2 & HK2 & HR3 & HX1 & HT0 & HH & HS).
  destruct (Clear HR0 8 [0; 2; 2; 2] [1] ltac:(exists 4; reflexivity)
              ltac:(repeat constructor; [exists 0 | exists 1 | exists 1 | exists 1]; reflexivity)
              ltac:(simpl; lia) ltac:(intros; lia)) as [C _].
  assert (EY : clr 0 8 [0; 2; 2; 2] = Gq 3 (Gq 2 (Gq 1 8))) by reflexivity.
  rewrite EY in C.
  set (Z := Gq 2 (Gq 1 8)) in *.
  assert (HZ : 6 <= Z) by (pose proof (Gq_ge6 2 (Gq 1 8)); unfold Z; lia).
  destruct (Gq_split2 2 Z HZ) as [v [Ev Hv]].
  pose proof (f_id 4 Z).
  destruct (G_form 2 v ltac:(lia) ltac:(lia)) as [N1 [EN1 HvN]].
  rewrite <- Ev in EN1.
  destruct (half_of_form _ _ EN1) as [y1 Ey1].
  pose proof (Gq_ge6 3 Z).
  exists y1, N1. split; [| split; [rewrite <- Ey1; exact EN1 | split; [| lia]]].
  - eapply evstep_trans; [exact HS |]. unfold Term. rewrite <- Ey1. exact C.
  - assert (H8 : f 2 8 <= Gq 1 8) by (apply G_f1; lia).
    assert (HG18 : 4 <= Gq 1 8) by (pose proof (Gq_ge6 1 8); lia).
    assert (HfZ : f 3 (Gq 1 8) <= Z) by (apply G_f1; exact HG18).
    exact (Nat.le_trans _ _ _ (f_mono 4 _ _ (Nat.le_trans _ _ _ (f_mono 3 _ _ H8) HfZ))
             (Nat.le_trans _ _ _ Hv HvN)).
Qed.

Theorem q9_score2_from_rules : all_rules ->
  exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ f_omega1 (f 4 (f 3 (f 2 8))) < N.
Proof.
  intros Hall.
  destruct (start_terminal2 Hall) as (y1 & N1 & R0 & EY1 & HM & Hy1).
  assert (HN1 : 1 <= N1) by (pose proof (f_id 4 (f 3 (f 2 8))); pose proof (f_id 3 (f 2 8));
                              pose proof (f_id 2 8); lia).
  destruct (first_epochs Hall y1 N1 EY1 HN1 Hy1) as (c & n & R & Hc & Ho & Hn).
  exists c, n. split; [eapply evstep_trans; eassumption | split; [exact Hc | split; [exact Ho |]]].
  apply (Nat.le_lt_trans _ _ _ (f_omega1_mono _ _ HM)).
  apply (Nat.le_lt_trans _ (iter (N1 + 2) f_omega (2 * y1))); [| exact Hn].
  unfold f_omega1.
  assert (HY : N1 <= 2 * y1).
  { pose proof (Nat.pow_gt_lin_r 3 N1 ltac:(lia)). lia. }
  transitivity (iter N1 f_omega (2 * y1)).
  - apply iter_mono_x; [apply f_omega_mono | exact HY].
  - apply iter_mono_n; [apply f_omega_id | lia].
Qed.

(** ** Arrows versus f *)

Lemma arrow_props : forall n, (forall z, 1 <= z -> z + 1 <= arrow n 3 z) /\
  (forall a b, a <= b -> arrow n 3 a <= arrow n 3 b).
Proof.
  induction n as [| n [Hinc Hmono]].
  - split; intros; simpl; lia.
  - assert (Hid : forall a, a <= arrow n 3 a).
    { intros [| a]; [lia |]. specialize (Hinc (S a) ltac:(lia)). lia. }
    split.
    + intros z Hz. simpl arrow. pose proof (iter_lin1 (arrow n 3) Hinc z 1 ltac:(lia)). lia.
    + intros a b Hab. simpl arrow. apply iter_mono_n; [exact Hid | exact Hab].
Qed.

Lemma arrow_f : forall n y, 1 <= y -> arrow n 3 y <= f (S n) (2 * y).
Proof.
  induction n as [| n IH]; intros y Hy.
  - rewrite f1. simpl. lia.
  - destruct (arrow_props n) as [Hinc Hmono].
    assert (Hj : forall j, 1 <= iter j (arrow n 3) 1 /\
                           2 * iter j (arrow n 3) 1 <= iter (2 * j) (f (S n)) (2 * y)).
    { induction j as [| j [Ha Hc]].
      - simpl. lia.
      - replace (2 * S j) with (S (S (2 * j))) by lia.
        change (iter (S j) (arrow n 3) 1) with (arrow n 3 (iter j (arrow n 3) 1)).
        change (iter (S (S (2 * j))) (f (S n)) (2 * y))
          with (f (S n) (f (S n) (iter (2 * j) (f (S n)) (2 * y)))).
        set (a := iter j (arrow n 3) 1) in *. set (c := iter (2 * j) (f (S n)) (2 * y)) in *.
        pose proof (Hinc a Ha). pose proof (IH a Ha).
        pose proof (f_mono (S n) _ _ Hc).
        pose proof (f_dbl (S n) (f (S n) c) ltac:(lia)). lia. }
    destruct (Hj y) as [_ H2]. simpl arrow. rewrite f_S. lia.
Qed.

(** f k (2 f k x) <= f (k+1) (x+2) *)
Lemma f_step2 : forall k x, 1 <= k -> 1 <= x -> f k (2 * f k x) <= f (S k) (S (S x)).
Proof.
  intros k x Hk Hx. rewrite f_S.
  assert (H3 : iter 3 (f k) x <= iter (S (S x)) (f k) (S (S x))).
  { transitivity (iter 3 (f k) (S (S x))).
    - apply iter_mono_x; [apply f_mono | lia].
    - apply iter_mono_n; [apply f_id | lia]. }
  change (iter 3 (f k) x) with (f k (f k (f k x))) in H3.
  pose proof (f_dbl k (f k x) Hk) as D. pose proof (f_mono k _ _ D). lia.
Qed.

Lemma arrow333_le_f48 : arrow 3 3 3 <= f 4 8.
Proof.
  assert (A1 : arrow 3 3 1 = 3) by reflexivity.
  assert (B2 : arrow 3 3 2 <= f 3 6).
  { rewrite arrow_S_S, A1. exact (arrow_f 2 3 ltac:(lia)). }
  pose proof (arrow_props 3) as [Hinc _].
  assert (B3 : arrow 3 3 3 <= f 3 (2 * f 3 6)).
  { rewrite arrow_S_S. pose proof (Hinc 2 ltac:(lia)).
    pose proof (arrow_f 2 (arrow 3 3 2) ltac:(lia)).
    pose proof (f_mono 3 _ _ (proj1 (Nat.mul_le_mono_pos_l _ _ 2 ltac:(lia)) B2)). lia. }
  pose proof (f_step2 3 6 ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma arrow333_le_M : arrow 3 3 3 <= f 4 (f 3 (f 2 8)).
Proof.
  pose proof (f_id 3 (f 2 8)). pose proof (f_id 2 8).
  pose proof (f_mono 4 8 (f 3 (f 2 8)) ltac:(lia)). pose proof arrow333_le_f48. lia.
Qed.

Theorem q9_score_arrow_from_rules : all_rules ->
  exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ f_omega1 (arrow 3 3 3) < N.
Proof.
  intros Hall. destruct (q9_score2_from_rules Hall) as (c & N & R & Hc & Ho & HN).
  exists c, N. split; [exact R | split; [exact Hc | split; [exact Ho |]]].
  exact (Nat.le_lt_trans _ _ _ (f_omega1_mono _ _ arrow333_le_M) HN).
Qed.

(** ** Graham's sequence *)

Lemma fw_ge6 : forall x, 2 <= x -> x + 6 <= f_omega x.
Proof.
  intros x Hx. unfold f_omega.
  pose proof (f_level_mono (x - 2) 2 x ltac:(lia)) as L. replace (x - 2 + 2) with x in L by lia.
  assert (H2 : iter 2 (f 1) x <= f 2 x) by (rewrite f_S; apply iter_mono_n; [apply f_id | exact Hx]).
  change (iter 2 (f 1) x) with (f 1 (f 1 x)) in H2. rewrite !f1 in H2. lia.
Qed.

Lemma arrow33_ge4 : forall m, 4 <= arrow m 3 3.
Proof.
  intros [| m]. - simpl. lia.
  - destruct (arrow_props (S m)) as [Hinc _]. pose proof (Hinc 3 ltac:(lia)). lia.
Qed.

Lemma graham_step : forall g, 2 <= g -> arrow g 3 3 <= f_omega (f_omega g).
Proof.
  intros g Hg. pose proof (arrow_f g 3 ltac:(lia)) as A.
  pose proof (f_level_mono 5 (S g) 6 ltac:(lia)) as L.
  pose proof (f_mono (5 + S g) 6 (g + 6) ltac:(lia)) as L2.
  replace (5 + S g) with (g + 6) in L, L2 by lia.
  pose proof (f_omega_mono (g + 6) (f_omega g) (fw_ge6 g Hg)).
  assert (E : f_omega (g + 6) = f (g + 6) (g + 6)) by reflexivity. simpl (2 * 3) in A. lia.
Qed.

Lemma graham_le_iter : forall n, graham n <= iter (2 * n) f_omega 4.
Proof.
  induction n as [| n IH]. - simpl. lia.
  - assert (Hg : 2 <= graham n) by (destruct n; [simpl; lia | simpl; pose proof (arrow33_ge4 (graham n)); lia]).
    change (graham (S n)) with (arrow (graham n) 3 3).
    replace (2 * S n) with (S (S (2 * n))) by lia.
    change (iter (S (S (2 * n))) f_omega 4) with (f_omega (f_omega (iter (2 * n) f_omega 4))).
    pose proof (graham_step (graham n) Hg).
    pose proof (f_omega_mono _ _ (f_omega_mono _ _ IH)). lia.
Qed.

Lemma graham_le : forall n, graham n <= f_omega1 (2 * n + 4).
Proof.
  intros n. pose proof (graham_le_iter n). unfold f_omega1.
  assert (iter (2 * n) f_omega 4 <= iter (2 * n + 4) f_omega (2 * n + 4)).
  { transitivity (iter (2 * n) f_omega (2 * n + 4)).
    - apply iter_mono_x; [apply f_omega_mono | lia].
    - apply iter_mono_n; [apply f_omega_id | lia]. }
  lia.
Qed.

Lemma f2_8 : f 2 8 = 2048.
Proof. reflexivity. Qed.

Lemma graham_64_le_M : graham 64 <= f_omega1 (f 4 (f 3 (f 2 8))).
Proof.
  apply (Nat.le_trans _ _ _ (graham_le 64)). apply f_omega1_mono.
  pose proof (f_id 4 (f 3 (f 2 8))). pose proof (f_id 3 (f 2 8)). rewrite f2_8 in *. lia.
Qed.

Theorem q9_score_graham_from_rules : all_rules ->
  exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ graham 64 < N.
Proof.
  intros Hall. destruct (q9_score2_from_rules Hall) as (c & N & R & Hc & Ho & HN).
  exists c, N. split; [exact R | split; [exact Hc | split; [exact Ho |]]].
  exact (Nat.le_lt_trans _ _ _ graham_64_le_M HN).
Qed.

(** ** Graham at 3↑↑↑3 *)

Lemma f4_dbl4 : forall x, 2 <= x -> 2 * f 4 x + 4 <= f 4 (S (S x)).
Proof.
  intros x Hx. rewrite !f_S.
  assert (H1 : iter (S (S x)) (f 3) x <= iter (S (S x)) (f 3) (S (S x)))
    by (apply iter_mono_x; [apply f_mono | lia]).
  change (iter (S (S x)) (f 3) x) with (f 3 (f 3 (iter x (f 3) x))) in H1.
  set (w := iter x (f 3) x) in *.
  assert (Hw : x <= w) by (apply iter_ge, f_id).
  pose proof (f_dbl 3 w ltac:(lia)) as D1. pose proof (f_dbl 3 (f 3 w) ltac:(lia)) as D2.
  pose proof (f_mono 3 _ _ D1) as D3. lia.
Qed.

Lemma graham333_le_M : graham (arrow 3 3 3) <= f_omega1 (f 4 (f 3 (f 2 8))).
Proof.
  apply (Nat.le_trans _ _ _ (graham_le (arrow 3 3 3))). apply f_omega1_mono.
  pose proof arrow333_le_f48 as A. pose proof (f4_dbl4 8 ltac:(lia)) as B.
  assert (C : 10 <= f 3 (f 2 8)) by (pose proof (f_id 3 (f 2 8)); rewrite f2_8 in *; lia).
  pose proof (f_mono 4 _ _ C). lia.
Qed.

Theorem q9_score_graham333_from_rules : all_rules ->
  exists c N, c0 -->* c /\ halted tm c /\ ones c N /\ graham (arrow 3 3 3) < N.
Proof.
  intros Hall. destruct (q9_score2_from_rules Hall) as (c & N & R & Hc & Ho & HN).
  exists c, N. split; [exact R | split; [exact Hc | split; [exact Ho |]]].
  exact (Nat.le_lt_trans _ _ _ graham333_le_M HN).
Qed.

Print Assumptions q9_score2_from_rules.
Print Assumptions q9_score_arrow_from_rules.
Print Assumptions q9_score_graham_from_rules.
Print Assumptions q9_score_graham333_from_rules.
