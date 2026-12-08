From Stdlib Require Import Reals QArith Qreals Psatz.
From Bookmark Require Import Receiver LogBounds Soundness.
Local Open Scope Q_scope.

Lemma short_lower : (Q2R (1#14) < log2 (256#243))%R.
Proof.
  assert (no : ~ (Q2R ((-1)#14) <= log2 (243#256))%R).
  { intro atcut.
    apply (proj2 (power_cut_spec (243#256) (-1) 14 ltac:(reflexivity))) in atcut.
    vm_compute in atcut. discriminate. }
  replace (Q2R ((-1)#14)) with (-Q2R (1#14))%R in no by
    (change (- (1 * /14) = -1 * /14)%R; ring).
  assert (inv : log2 (256#243) = (-log2 (243#256))%R).
  { unfold log2. replace (Q2R (256#243)) with (/Q2R (243#256))%R by
      (change (/ (243 * /256) = 256 * /243)%R; field).
    rewrite ln_Rinv by (apply positive_real; reflexivity). unfold Rdiv; ring. }
  lra.
Qed.

Theorem short_winner x : 0 < x -> x < (1024#729) ->
   (day ((243#256)*x) < day x)%R.
Proof.
  intros pos bound. pose proof (day_falling (243#256) x ltac:(reflexivity) pos) as gain.
  assert (s : ((1 - (243#256))*x < (52#729))%Q) by lra.
  assert (edges : ((52#729) < (1#14))%Q) by reflexivity.
  apply Qlt_Rlt in s. apply Qlt_Rlt in edges.
  change (day x - day ((243#256)*x) = log2 (256#243) - Q2R ((1-(243#256))*x))%R in gain.
  pose proof short_lower. lra.
Qed.
Print Assumptions short_winner.
