(** * KDefs.v : the machine K1 = 1RB0LC_1LC1RA_1RE0LD_0RB0LG_1RF0RC_1LG1RZ_0LC1RB (Kropitz, BB(7)).
    The halt transition F1 (1RZ in bbchallenge notation, "---" here) is undefined: tmK1 (F, 1) = None. *)
From BB7 Require Import Individual72.

Definition tmK1 : TM := fun '(q, s) =>
  match q, s with
  | A, 0 => Some (1, R, B)  | A, 1 => Some (0, L, C)
  | B, 0 => Some (1, L, C)  | B, 1 => Some (1, R, A)
  | C, 0 => Some (1, R, E)  | C, 1 => Some (0, L, D)
  | D, 0 => Some (0, R, B)  | D, 1 => Some (0, L, G)
  | E, 0 => Some (1, R, F)  | E, 1 => Some (0, R, C)
  | F, 0 => Some (1, L, G)  | F, 1 => None
  | G, 0 => Some (0, L, C)  | G, 1 => Some (1, R, B)
  end.
