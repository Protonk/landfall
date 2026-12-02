import Arithmetic.HalfGrid

namespace Landfall.PegWitness

open WindowLaw ClockFold HalfGrid

noncomputable abbrev grid {e : ℕ} (k : Cell e) := Registered.gridPhase (e+1) k
noncomputable abbrev wordAt {e : ℕ} (p k : Cell e) := Registered.read (e+1) (e+1) p (grid k)

private theorem shifted {e : ℕ} (p k : Cell e) : address (e+1) (grid k + grid p) = k+p := by
  apply Fin.ext
  change Reader.address (wordAt p k) = _
  rw [Registered.read_address, Fin.val_add]
  have hk := congrArg Fin.val (cell_at_gridPhase k)
  change Reader.address (Pulse.phaseWord (e+1) (grid k)) = k.val at hk
  rw [hk]

private theorem folded_half {e : ℕ} (k : Cell e) : fold (k+half e) = fold k := by
  obtain ⟨b,s,rfl⟩ := Suffix.address_cases k
  cases b
  · rw [upper_pack, fold_pack, fold_pack]
  · rw [← upper_pack, add_assoc, twice_half, add_zero, upper_pack, fold_pack, fold_pack]

theorem antipodal_tail {e : ℕ} (p k : Cell e) : (wordAt p (k+half e)).tail = (wordAt p k).tail := by
  have idx (j : Cell e) : Reader.address (wordAt p j).tail = (fold (j+p)).val := by
    change Reader.address (Pulse.phaseWord (e+1) (grid j+grid p)).tail = _
    rw [clock_word, List.tail_cons, ← shifted p j, ← doubling_fold]
    rfl
  apply Reader.address_injective_at_length
  · simp [Registered.read, Pulse.phaseWord, Pulse.word_length, List.length_tail]
  · rw [idx, idx, add_right_comm k, folded_half]

/-- The witnesses are two equally weighted outcomes. The first argument is the omitted peg. -/
def atoms {e : ℕ} (p : Cell e) (second coin : Bool) : Cell e :=
  let t := -p
  if second then (if coin then t+half e else t-1)
  else (if coin then t-1+half e else t)

noncomputable def report {e : ℕ} (missing peg : Cell e) (second : Bool) (pulse : ℕ) :=
  eventMass (fun _ : Bool => (1/2 : ℝ))
    (fun coin => designated (e+1) peg pulse (grid (atoms missing second coin)))

private theorem grid_answer {e : ℕ} (q k : Cell e) : answer q (grid k) = window (windowShift q) k := by
  have w := answer_window (windowShift q) (grid k)
  rw [windowShift_involutive e q, cell_at_gridPhase] at w
  exact w

private theorem opposite_cell {e : ℕ} (j k : Cell e) : window j (k+half e) = !window j k := by
  convert opposite_window j k using 1
  unfold window
  have negh := neg_eq_of_add_eq_zero_left (twice_half e)
  rw [show k-(j+half e) = (k-j)+half e by rw [sub_add_eq_sub_sub, sub_eq_add_neg (k-j), negh]]
  rw [show k+half e-j = (k-j)+half e by abel]

private theorem consecutive {e : ℕ} (j t : Cell e) :
    window j t ≠ window j (t-1) ↔ t=j ∨ t=j+half e := by
  have step (k : Cell e) : window k (t-1) = window (k+1) t := by
    unfold window
    rw [show t-1-k=t-(k+1) by abel]
  have a := leaves_window j t
  have b := leaves_window (j+half e) t
  rw [show j+half e+1=j+1+half e by abel, opposite_window, opposite_window] at b
  rw [step]
  cases h : window j t <;> cases h' : window (j+1) t <;> simp_all

private theorem crosses_iff {e : ℕ} (p q : Cell e) :
    window (windowShift q) (-p) ≠ window (windowShift q) (-p-1) ↔ q=p ∨ q=p+half e := by
  rw [consecutive, windowShift]
  have twice := twice_half e
  constructor
  · rintro (h|h)
    · exact Or.inr (by calc q = (half e-q)+q+p := by rw [← h]; abel
                            _ = p+half e := by abel)
    · left
      calc q = (half e-q+half e)+q+p := by rw [← h]; abel
           _ = p+(half e+half e) := by abel
           _ = p := by rw [twice,add_zero]
  · rintro (eq|eq) <;> subst q
    · right
      calc -p = -(p)+(half e+half e) := by rw [twice,add_zero]
           _ = half e-p+half e := by abel
    · left; abel

theorem first_report {e : ℕ} (p q : Cell e) :
    report p q false 0 ≠ report p q true 0 ↔ q=p ∨ q=p+half e := by
  rw [← crosses_iff]
  simp only [report, eventMass, Fintype.sum_bool, atoms, Bool.false_eq_true, if_false, if_true, first_designated,
    grid_answer, opposite_cell]
  cases window (windowShift q) (-p) <;> cases window (windowShift q) (-p-1) <;> norm_num

theorem later_reports {e : ℕ} (p q : Cell e) (r : ℕ) :
    report p q false (r+1) = report p q true (r+1) := by
  have later (k : Cell e) : designated (e+1) q (r+1) (grid (k+half e)) =
      designated (e+1) q (r+1) (grid k) := by
    unfold designated
    rw [← List.drop_tail, ← List.drop_tail, antipodal_tail]
  simp only [report, eventMass, Fintype.sum_bool, atoms, Bool.false_eq_true, if_false, if_true, later]
  ring

theorem omitted_pair {e : ℕ} (p q : Cell e) (lo : q ≠ p) (hi : q ≠ p+half e) (r : ℕ) :
    report p q false r = report p q true r := by
  cases r with
  | zero => exact not_not.mp (fun ne => ((first_report p q).1 ne).elim lo hi)
  | succ r => exact later_reports p q r

theorem two_cell_laws {e : ℕ} (he : 0<e) (p : Cell e) (second : Bool) :
    (∑ _ : Bool, (1/2 : ℝ)) = 1 ∧ atoms p second false ≠ atoms p second true := by
  refine ⟨by norm_num [Fintype.sum_bool], ?_⟩
  have large : 1 < (half e).val := Nat.one_lt_two_pow (by omega)
  have one : (1 : Cell e).val = 1 := (Fin.val_one' _).trans (Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)))
  have ne : half e ≠ 1 := by intro h; rw [h,one] at large; omega
  have negH := neg_eq_of_add_eq_zero_left (twice_half e)
  cases second <;> simp only [atoms, Bool.false_eq_true, if_true, if_false] <;> intro h <;> apply ne
  · calc
      half e = (-p-1+half e)-(-p)+1 := by abel
      _ = 1 := by rw [← h]; simp
  · calc
      half e = -(half e) := negH.symm
      _ = (-p)-(-p+half e) := by abel
      _ = 1 := by rw [← h]; abel

/-- A family distinguishing all finite probability laws must meet every antipodal pair.
    It suffices to test this necessary condition on the two-atom sources above. -/
theorem peg_lower_bound {e : ℕ} (pegs : Finset (Cell e))
    (distinguishes : ∀ p : Cell e, ∃ q ∈ pegs, ∃ r, report p q false r ≠ report p q true r) :
    2^e ≤ pegs.card := by
  have covers : Finset.univ ⊆ pegs.image fold := by
    intro s _
    obtain ⟨q,hq,r,ne⟩ := distinguishes (Suffix.pack false s)
    by_cases first : q=Suffix.pack false s
    · exact Finset.mem_image.mpr ⟨q,hq,first ▸ fold_pack ..⟩
    · have second : q=Suffix.pack false s+half e := by
        by_contra other
        exact ne (omitted_pair _ _ first other _)
      exact Finset.mem_image.mpr ⟨q,hq,by rw [second,folded_half,fold_pack]⟩
  simpa using (Finset.card_le_card covers).trans (Finset.card_image_le)

/-- The first pulse at the missing peg separates the actual depth law of the two sources. -/
theorem different_laws {e : ℕ} (p : Cell e) :
    mass (e+1) (fun _ : Bool => (1/2 : ℝ)) (fun c => grid (atoms p false c)) ≠
    mass (e+1) (fun _ : Bool => (1/2 : ℝ)) (fun c => grid (atoms p true c)) := by
  intro same
  apply ((first_report p p).2 (Or.inl rfl))
  have law (s : Bool) : report p p s 0 =
      windowMass (cellMass e (fun _ : Bool => (1/2 : ℝ)) (fun c => grid (atoms p s c))) (windowShift p) := by
    rw [← registered_eventMass, windowShift_involutive e p]
    simp [report, first_designated]
  rw [law,law]
  exact congrArg (fun μ => windowMass μ (windowShift p)) same

/-- Even restricted to two fair outcomes, reconstruction from separate marginal reports
    for the selected pegs entails the cardinal bound. A complete word is a different input. -/
theorem reconstruction_lower_bound {e : ℕ} (pegs : Finset (Cell e))
    (recover : ∀ x y : Bool → ℝ,
      (∀ q ∈ pegs, ∀ r : Fin (e+1),
        eventMass (fun _ : Bool => (1/2 : ℝ)) (fun c => designated (e+1) q r.val (x c)) =
        eventMass (fun _ : Bool => (1/2 : ℝ)) (fun c => designated (e+1) q r.val (y c))) →
      mass (e+1) (fun _ : Bool => (1/2 : ℝ)) x = mass (e+1) (fun _ : Bool => (1/2 : ℝ)) y) :
    2^e ≤ pegs.card := by
  apply peg_lower_bound
  intro p
  by_contra! all
  exact different_laws p (recover _ _ (fun q hq r => all q hq r.val))

end Landfall.PegWitness
