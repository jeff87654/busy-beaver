(** * KBound.v : lower bounds for K1's score sigmaK1 = 28 + 8 Xh + 2 A2.

    - f_omega(f_omega(W0 + 4)) <= Xh < sigmaK1 in the fast-growing hierarchy (fin_fgh textually as in FGH/Ord.v:
      f_0 n = n+1, f_(k+1) n = f_k^n(n), f_omega n = f_n n), where W0 + 4 = 2^^^4 (KArrow.W0_arrow).
    - 2 * W 20 5 + 7 < sigmaK1, where 2 * W 20 5 + 7 is the exact score of champ_231 (BB7/verify, U/W from
      BB7/verify/Defs.v). *)
From Coq Require Import Lia PeanoNat.
From BB7 Require Import Defs KFun.   (* U, W from Defs.v *)
Local Open Scope nat_scope.

(** ** iteration *)
Definition mono (f : nat -> nat) : Prop := forall x y, x <= y -> f x <= f y.
Definition expand (f : nat -> nat) : Prop := forall x, x < f x.

Lemma iter_mono : forall f n, mono f -> mono (iter n f).
Proof. intros f n Hf. induction n; intros x y H; simpl; [exact H | apply Hf, IHn, H]. Qed.

Lemma iter_ge : forall f n x, expand f -> x + n <= iter n f x.
Proof. intros f n x Hf. induction n; simpl; [lia | specialize (Hf (iter n f x)); lia]. Qed.

Lemma iter_mono_n : forall f n m x, expand f -> n <= m -> iter n f x <= iter m f x.
Proof.
  intros f n m x Hf H. replace m with ((m - n) + n) by lia. rewrite iter_add.
  pose proof (iter_ge f (m - n) (iter n f x) Hf). lia.
Qed.

Lemma iter_le_fun : forall f g n x, (forall y, f y <= g y) -> mono g -> iter n f x <= iter n g x.
Proof.
  intros f g n x Hfg Hg. induction n; simpl; [lia |].
  eapply Nat.le_trans; [apply Hfg | apply Hg, IHn].
Qed.

Lemma Nat_iter_iter : forall n f x, Nat.iter n f x = iter n f x.
Proof. induction n; intros; simpl; [reflexivity | rewrite IHn; reflexivity]. Qed.

(** ** g0 and G *)
Lemma g0_mono : mono g0.
Proof. intros x y H. unfold g0. lia. Qed.

Lemma g0_expand : expand g0.
Proof. intros x. unfold g0. lia. Qed.

Lemma G_mono_expand : forall K, mono (G K) /\ expand (G K).
Proof.
  induction K as [| K [Hm He]].
  - split.
    + intros x y H. rewrite !G_0. apply iter_mono_n; [exact g0_expand | lia].
    + intros x. rewrite G_0. pose proof (iter_ge g0 (x + 2) 0 g0_expand). lia.
  - split.
    + intros x y H. rewrite !G_S. apply iter_mono_n; [exact He | lia].
    + intros x. rewrite G_S. pose proof (iter_ge (G K) (x + 2) 0 He). lia.
Qed.

Lemma G_mono : forall K, mono (G K).
Proof. intros. apply G_mono_expand. Qed.

Lemma G_expand : forall K, expand (G K).
Proof. intros. apply G_mono_expand. Qed.

Lemma G_level_S : forall K w, G K w <= G (S K) w.
Proof.
  intros. rewrite G_S. replace (w + 2) with (S (w + 1)) by lia. simpl.
  apply G_mono. pose proof (iter_ge (G K) (w + 1) 0 (G_expand K)). lia.
Qed.

Lemma G_level : forall K K' w, K <= K' -> G K w <= G K' w.
Proof.
  intros K K' w H. induction H; [lia |]. eapply Nat.le_trans; [exact IHle | apply G_level_S].
Qed.

Lemma iter_g0_lin : forall k, 4 * k <= iter k g0 0.
Proof. induction k; simpl; [lia | unfold g0 at 1; lia]. Qed.

Lemma G0_lin : forall w, 8 * w + 12 <= G 0 w.
Proof.
  intros. rewrite G_0. replace (w + 2) with (S (w + 1)) by lia. simpl. unfold g0 at 1.
  pose proof (iter_g0_lin (w + 1)). lia.
Qed.

Lemma G_lin : forall K w, 8 * w + 12 <= G K w.
Proof. intros. eapply Nat.le_trans; [apply G0_lin | apply G_level; lia]. Qed.

Lemma pow2_ge : forall k, 1 <= k -> 2 ^ k <= iter k g0 0.
Proof.
  induction k; intros H; [lia |]. destruct k.
  - simpl. unfold g0. lia.
  - assert (2 ^ S k <= iter (S k) g0 0) by (apply IHk; lia).
    change (iter (S (S k)) g0 0) with (g0 (iter (S k) g0 0)). unfold g0 at 1.
    rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma sq_le_pow2 : forall x, x * x <= 2 ^ (x + 2).
Proof.
  assert (P4 : forall x, 4 <= 2 ^ (x + 2)) by (intros; change 4 with (2 ^ 2); apply Nat.pow_le_mono_r; lia).
  assert (A : forall x, 2 * x + 1 <= 2 ^ (x + 2)).
  { induction x; [simpl; lia |]. replace (S x + 2) with (S (x + 2)) by lia. rewrite Nat.pow_succ_r'.
    specialize (P4 x). lia. }
  induction x; [simpl; lia |].
  replace (S x + 2) with (S (x + 2)) by lia. rewrite Nat.pow_succ_r'.
  specialize (A x). nia.
Qed.

Lemma G0_sq : forall w, w * w <= G 0 w.
Proof.
  intros. rewrite G_0. eapply Nat.le_trans; [apply sq_le_pow2 | apply pow2_ge; lia].
Qed.

Lemma G_sq : forall K w, w * w <= G K w.
Proof. intros. eapply Nat.le_trans; [apply G0_sq | apply G_level; lia]. Qed.

(** ** The fast-growing hierarchy (textually as fin_fgh in FGH/Ord.v) *)
Fixpoint fin_fgh (k n : nat) : nat :=
  match k with
  | O => S n
  | S k' => Nat.iter n (fin_fgh k') n
  end.

Lemma iter_K_lin : forall K k y, (S k) * y <= iter k (G K) y.
Proof.
  intros K k y. induction k; simpl; [lia |].
  pose proof (G_lin K (iter k (G K) y)). lia.
Qed.

Lemma fgh_G : forall K w, fin_fgh (S K) w <= G K (S K * w).
Proof.
  induction K; intros w.
  - assert (E : forall m x, Nat.iter m (fin_fgh 0) x = m + x).
    { induction m; intros x; [reflexivity |]. change (Nat.iter (S m) (fin_fgh 0) x) with (S (Nat.iter m (fin_fgh 0) x)).
      rewrite IHm. lia. }
    change (fin_fgh 1 w) with (Nat.iter w (fin_fgh 0) w). rewrite E, Nat.mul_1_l.
    pose proof (G0_lin w). lia.
  - change (fin_fgh (S (S K)) w) with (Nat.iter w (fin_fgh (S K)) w). rewrite Nat_iter_iter.
    set (H := fun y => G K (S K * y)).
    assert (HH : forall y, fin_fgh (S K) y <= H y) by (intros; apply IHK).
    assert (Hm : mono H) by (intros x y Hxy; unfold H; apply G_mono; nia).
    assert (HB : forall y, H y <= iter (S K) (G K) y).
    { intros y. unfold H. simpl. apply G_mono. pose proof (iter_K_lin K K y). lia. }
    assert (HI : forall n x, iter n H x <= iter (n * S K) (G K) x).
    { induction n; intros x; [simpl; lia |].
      change (iter (S n) H x) with (H (iter n H x)).
      eapply Nat.le_trans; [apply HB |].
      replace (S n * S K) with (S K + n * S K) by lia. rewrite iter_add.
      apply iter_mono; [apply G_mono | apply IHn]. }
    eapply Nat.le_trans; [apply iter_le_fun; [exact HH | exact Hm] |].
    eapply Nat.le_trans; [apply HI |].
    rewrite G_S.
    replace (S (S K) * w + 2) with (w * S K + (w + 2)) by lia. rewrite iter_add.
    apply iter_mono; [apply G_mono |].
    pose proof (iter_ge (G K) (w + 2) 0 (G_expand K)). lia.
Qed.

Lemma fw_G : forall n, 1 <= n -> fin_fgh n n <= G (n - 1) (n * n).
Proof.
  intros n Hn. destruct n as [| m]; [lia |]. replace (S m - 1) with m by lia. apply fgh_G.
Qed.

(** ** The run's numbers *)
Lemma W0_eq : W0 = G 1 (G 1 0).
Proof. reflexivity. Qed.

Lemma G2_0 : G 2 0 = W0.
Proof. rewrite G_S. reflexivity. Qed.

Lemma W0_ge : 108 <= W0.
Proof.
  rewrite W0_eq. pose proof (G_lin 1 (G 1 0)). pose proof (G_lin 1 0). lia.
Qed.

Lemma A1_ge : 2 <= A1.
Proof. unfold A1. pose proof W0_ge. lia. Qed.

Lemma W1_eq : W1 = G A1 (iter 3 (G A1) 0).
Proof. reflexivity. Qed.

Lemma iter3_ge_W0sq : W0 * W0 <= iter 3 (G A1) 0.
Proof.
  change (iter 3 (G A1) 0) with (G A1 (G A1 (G A1 0))).
  assert (E1 : W0 <= G A1 0) by (rewrite <- G2_0; apply G_level; apply A1_ge).
  assert (E2 : G A1 0 <= G A1 (G A1 0)) by (pose proof (G_expand A1 (G A1 0)); lia).
  eapply Nat.le_trans; [| apply G_sq].
  apply Nat.mul_le_mono; lia.
Qed.

Lemma fwW0_le_W1 : fin_fgh W0 W0 <= W1.
Proof.
  pose proof W0_ge as H0.
  eapply Nat.le_trans; [apply fw_G; lia |].
  rewrite W1_eq.
  eapply Nat.le_trans; [apply G_level with (K' := A1); unfold A1; lia |].
  apply G_mono. apply iter3_ge_W0sq.
Qed.

Lemma W1_ge : W0 * W0 + 1 <= W1.
Proof.
  rewrite W1_eq. pose proof (G_expand A1 (iter 3 (G A1) 0)). pose proof iter3_ge_W0sq. lia.
Qed.

Lemma A2_ge : S A1 <= A2.
Proof. unfold A2, A1. pose proof W1_ge. pose proof W0_ge. nia. Qed.

Lemma GA2_GA2_0 : W1 <= G A2 (G A2 0).
Proof.
  assert (L1 : G (S A1) 0 <= G A2 0) by (apply G_level, A2_ge).
  assert (L2 : G (S A1) (G (S A1) 0) <= G A2 (G A2 0)).
  { eapply Nat.le_trans; [apply G_mono, L1 | apply G_level, A2_ge]. }
  eapply Nat.le_trans; [| exact L2].
  rewrite (G_S A1 (G (S A1) 0)).
  assert (L3 : 2 <= G (S A1) 0) by (pose proof (G_lin (S A1) 0); lia).
  eapply Nat.le_trans; [| apply iter_mono_n with (n := 4); [apply G_expand | lia]].
  rewrite W1_eq. reflexivity.
Qed.

Lemma Xh_eq : Xh = iter (W0 + 2) (G A2) 0.
Proof. reflexivity. Qed.

Lemma Xh_ge : forall y, y <= W1 -> G A2 (y * y) <= Xh.
Proof.
  intros y Hy. rewrite Xh_eq. pose proof W0_ge.
  replace (W0 + 2) with (S (W0 + 1)) by lia. change (iter (S (W0 + 1)) (G A2) 0) with (G A2 (iter (W0 + 1) (G A2) 0)).
  apply G_mono.
  eapply Nat.le_trans; [| apply iter_mono_n with (n := 3); [apply G_expand | lia]].
  change (iter 3 (G A2) 0) with (G A2 (G A2 (G A2 0))).
  eapply Nat.le_trans; [| apply G_sq].
  pose proof GA2_GA2_0. apply Nat.mul_le_mono; lia.
Qed.

Lemma fgh_ge : forall k n, n <= fin_fgh k n.
Proof.
  induction k; intros n; simpl; [lia |]. rewrite Nat_iter_iter.
  assert (E : forall m x, x <= iter m (fin_fgh k) x).
  { induction m; intros x; simpl; [lia | specialize (IHk (iter m (fin_fgh k) x)); specialize (IHm x); lia]. }
  apply E.
Qed.

(** f_omega(f_omega(W0)) <= Xh < sigma. *)
Theorem fgh_le_Xh : fin_fgh (fin_fgh W0 W0) (fin_fgh W0 W0) <= Xh.
Proof.
  pose proof W0_ge as H0.
  pose proof fwW0_le_W1 as HF.
  pose proof (fgh_ge W0 W0) as HF0.
  eapply Nat.le_trans; [apply fw_G; lia |].
  eapply Nat.le_trans; [apply G_level with (K' := A2); unfold A2; lia |].
  apply Xh_ge; exact HF.
Qed.

(** The same with the argument 2^^^4 = W0 + 4 itself (KArrow.v): f_omega(f_omega(W0 + 4)) <= Xh. *)
Lemma W0_4_sq : (W0 + 4) * (W0 + 4) <= iter 3 (G A1) 0.
Proof.
  change (iter 3 (G A1) 0) with (G A1 (G A1 (G A1 0))).
  assert (E1 : W0 <= G A1 0) by (rewrite <- G2_0; apply G_level; apply A1_ge).
  assert (E2 : W0 + 4 <= G A1 (G A1 0)) by (pose proof (G_lin A1 (G A1 0)); lia).
  eapply Nat.le_trans; [| apply G_sq].
  apply Nat.mul_le_mono; lia.
Qed.

Theorem fgh4_le_Xh : fin_fgh (fin_fgh (W0 + 4) (W0 + 4)) (fin_fgh (W0 + 4) (W0 + 4)) <= Xh.
Proof.
  pose proof W0_ge as H0.
  assert (HF : fin_fgh (W0 + 4) (W0 + 4) <= W1).
  { eapply Nat.le_trans; [apply fw_G; lia |].
    rewrite W1_eq.
    eapply Nat.le_trans; [apply G_level with (K' := A1); unfold A1; lia |].
    apply G_mono. apply W0_4_sq. }
  pose proof (fgh_ge (W0 + 4) (W0 + 4)) as HF0.
  eapply Nat.le_trans; [apply fw_G; lia |].
  eapply Nat.le_trans; [apply G_level with (K' := A2); unfold A2; lia |].
  apply Xh_ge; exact HF.
Qed.

Theorem fgh_bound : fin_fgh (fin_fgh W0 W0) (fin_fgh W0 W0) < sigmaK1.
Proof. pose proof fgh_le_Xh. unfold sigmaK1. lia. Qed.

(** ** champ_231 (BB7/verify): score 2 * W 20 5 + 7, with U, W from BB7/verify/Defs.v *)
Lemma G_0_ge : forall K, 1 <= K -> 108 <= G K 0.
Proof.
  intros K HK. eapply Nat.le_trans; [| apply G_level with (K := 1); exact HK].
  rewrite G_S. change (iter (0 + 2) (G 0) 0) with (G 0 (G 0 0)).
  pose proof (G0_lin (G 0 0)). pose proof (G0_lin 0). lia.
Qed.

Lemma UW_le : forall j, j <= 100 ->
  (forall x, U j x <= G (2 * j) x) /\ (forall B, W j B <= iter j (G (2 * j)) B).
Proof.
  induction j; intros Hj.
  - split; intros; [change (U 0 x) with (3 * x + 9); pose proof (G0_lin x); simpl; lia | simpl; reflexivity].
  - destruct (IHj ltac:(lia)) as [HU HW].
    assert (Lv : forall y, G (2 * j) y <= G (2 * S j) y) by (intros; apply G_level; lia).
    split.
    + intros x. change (U (S j) x) with (iter (x + 2 - j) (U j) (W j 3)).
      eapply Nat.le_trans; [apply iter_le_fun; [exact HU | apply G_mono] |].
      eapply Nat.le_trans; [apply iter_mono; [apply G_mono | apply HW] |].
      assert (H3 : 3 <= G (2 * j) 0) by (pose proof (G_lin (2 * j) 0); lia).
      eapply Nat.le_trans; [apply iter_mono; [apply G_mono | apply iter_mono; [apply G_mono | exact H3]] |].
      change (iter j (G (2 * j)) (G (2 * j) 0)) with (iter j (G (2 * j)) (iter 1 (G (2 * j)) 0)).
      rewrite <- !iter_add.
      eapply Nat.le_trans; [apply iter_mono_n with (m := x + 1 + j + 2); [apply G_expand | lia] |].
      rewrite <- G_S. replace (S (2 * j)) with (2 * j + 1) by lia.
      replace (2 * S j) with (S (2 * j + 1)) by lia. rewrite (G_S (2 * j + 1) x).
      replace (x + 2) with (S (x + 1)) by lia. change (iter (S (x + 1)) (G (2 * j + 1)) 0)
        with (G (2 * j + 1) (iter (x + 1) (G (2 * j + 1)) 0)).
      apply G_mono.
      assert (E : iter (x + 1) (G (2 * j + 1)) 0 = iter x (G (2 * j + 1)) (G (2 * j + 1) 0))
        by (replace (x + 1) with (S x) by lia; apply iter_S_r).
      rewrite E.
      pose proof (iter_ge (G (2 * j + 1)) x (G (2 * j + 1) 0) (G_expand _)).
      pose proof (G_0_ge (2 * j + 1) ltac:(lia)). lia.
    + intros B. change (W (S j) B) with (U j (W j B)).
      eapply Nat.le_trans; [apply HU |].
      eapply Nat.le_trans; [apply G_mono, HW |].
      change (G (2 * j) (iter j (G (2 * j)) B)) with (iter (S j) (G (2 * j)) B).
      apply iter_le_fun; [exact Lv | apply G_mono].
Qed.

Lemma W20_5 : W 20 5 <= G 41 19.
Proof.
  destruct (UW_le 20 ltac:(lia)) as [_ HW].
  assert (HW' : W 20 5 <= iter 20 (G 40) 5) by exact (HW 5).
  assert (H5 : 5 <= G 40 0) by (pose proof (G_lin 40 0); lia).
  assert (E : G 41 19 = iter 20 (G 40) (G 40 0)).
  { rewrite G_S. replace (19 + 2) with (20 + 1) by lia. rewrite iter_add. reflexivity. }
  rewrite E. eapply Nat.le_trans; [exact HW' |]. apply iter_mono; [apply G_mono | exact H5].
Qed.

Theorem champ231_lt_Xh : 2 * W 20 5 + 7 < Xh.
Proof.
  pose proof W20_5 as H1. pose proof W0_ge as H0. pose proof A2_ge as HA2. pose proof A1_ge as HA1.
  assert (HX : G A2 (G 41 19) <= Xh).
  { rewrite Xh_eq. replace (W0 + 2) with (S (W0 + 1)) by lia.
    change (iter (S (W0 + 1)) (G A2) 0) with (G A2 (iter (W0 + 1) (G A2) 0)).
    apply G_mono.
    eapply Nat.le_trans; [| apply iter_mono_n with (n := 21); [apply G_expand | lia]].
    rewrite G_S. apply iter_le_fun; [| apply G_mono].
    intros y. apply G_level. unfold A2.
    pose proof W1_ge. nia. }
  pose proof (G_lin A2 (G 41 19)). lia.
Qed.

Theorem beats_champ231 : 2 * W 20 5 + 7 < sigmaK1.
Proof. pose proof champ231_lt_Xh. unfold sigmaK1. lia. Qed.
