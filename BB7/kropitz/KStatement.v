(** * KStatement.v : what is proved about Kropitz's BB(7) machine K1, in terms of KDefs.v, Defs.v, KFun.v,
    KBound.v, KArrow.v and busycoq's TM.v only.

    K1 = 1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB   (bbchallenge notation; here F1 = "---", undefined).
    The halt: F reads a 1 (1RZ writes 1 over it), so the score is the number of ones on the halted tape.

    sigmaK1 = 28 + 8 Xh + 2 A2 (KFun.v), with g0 w = 2w+4, G 0 w = g0^(w+2)(0), G (K+1) w = (G K)^(w+2)(0) and
      W0 = G 1 (G 1 0) = 2^^^4 - 4,  A1 = 2(W0-1),  W1 = G A1 ((G A1)^3 0),  A2 = 2(W1-1),  Xh = (G A2)^(W0+2)(0).
    (Ov K m w = (stepf K)^m w with stepf 0 = g0, stepf (K+1) = G K.) *)
From BB7 Require Import Individual72.
From Coq Require Import Lia PeanoNat String Ascii.
From BB7 Require Import KDefs Defs Uniq KFun KBound KArrow KMain.
(* re-import so that the state names A..G shadow KFun.G again *)
From BB7 Require Import Individual72.
Local Open Scope nat_scope.

(** ** The table, against the machine string (7 groups of 6 characters separated by "_"; the transition
    (state i, symbol j) is the three characters at 7 i + 3 j; "---" is undefined, i.e. None). *)
Definition p_sym (c : ascii) : option Sym :=
  if Ascii.eqb c "0"%char then Some S0 else if Ascii.eqb c "1"%char then Some S1 else None.
Definition p_dir (c : ascii) : option dir :=
  if Ascii.eqb c "L"%char then Some L else if Ascii.eqb c "R"%char then Some R else None.
Definition p_st (c : ascii) : option Q :=
  match c with
  | "A"%char => Some A | "B"%char => Some B | "C"%char => Some C | "D"%char => Some D | "E"%char => Some E
  | "F"%char => Some F | "G"%char => Some G | _ => None
  end.
Definition st_idx (q : Q) : nat :=
  match q with A => 0 | B => 1 | C => 2 | D => 3 | E => 4 | F => 5 | G => 6 end.
Definition sym_idx (s : Sym) : nat := match s with S0 => 0 | S1 => 1 end.

Definition parse_slot (str : string) (i j : nat) : option (Sym * dir * Q) :=
  let k := 7 * i + 3 * j in
  match String.get k str, String.get (k + 1) str, String.get (k + 2) str with
  | Some a, Some b, Some c =>
    match p_sym a, p_dir b, p_st c with
    | Some s, Some d, Some q => Some (s, d, q)
    | _, _, _ => None
    end
  | _, _, _ => None
  end.

Definition k1_string : string := "1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG---_0LC1RB".

Theorem k1_table : String.length k1_string = 48 /\
  forall q s, tmK1 (q, s) = parse_slot k1_string (st_idx q) (sym_idx s).
Proof. split; [reflexivity |]. intros q s. destruct q, s; reflexivity. Qed.

Theorem k1_halts : halts tmK1 c0.
Proof. exact K1_halts. Qed.

(** A halting configuration is reached from the blank tape, and it holds sigmaK1 ones. *)
Theorem k1_halting_config : exists c, c0 -[ tmK1 ]->* c /\ halted tmK1 c /\ ones c sigmaK1.
Proof. exact K1_halting_config. Qed.

(** The exact score: every halting configuration reached from the blank tape holds sigmaK1 ones. *)
Theorem k1_score : forall c N, c0 -[ tmK1 ]->* c -> halted tmK1 c -> ones c N -> N = sigmaK1.
Proof. exact K1_score. Qed.

(** f_omega(f_omega(2^^^4)) < sigma, with 2^^^4 = W0 + 4 (fin_fgh as in FGH/Ord.v, arrow as in BB7/verify/Defs.v). *)
Theorem k1_fgh : forall c N, c0 -[ tmK1 ]->* c -> halted tmK1 c -> ones c N ->
  fin_fgh (fin_fgh (arrow 3 2 4) (arrow 3 2 4)) (fin_fgh (arrow 3 2 4) (arrow 3 2 4)) < N /\ W0 + 4 = arrow 3 2 4.
Proof.
  intros c N H1 H2 H3. rewrite (k1_score c N H1 H2 H3). rewrite <- W0_arrow.
  split; [pose proof fgh4_le_Xh; unfold sigmaK1; lia | reflexivity].
Qed.

(** champ_231 (BB7/verify) has sigma = 2 * W 20 5 + 7 (c231_score; U, W from Defs.v): the score here is larger. *)
Theorem k1_beats_champ231 : forall c N, c0 -[ tmK1 ]->* c -> halted tmK1 c -> ones c N -> 2 * W 20 5 + 7 < N.
Proof. intros c N H1 H2 H3. rewrite (k1_score c N H1 H2 H3). exact beats_champ231. Qed.
