import Arithmetic.Merge
import Mathlib.Data.List.Induction

namespace Landfall.Reader

abbrev Charge (σ : Type) := ℕ → σ → Bool → ℝ

/-- Only the layer, control state and current bit are available at an emission. -/
def run {σ R : Type} [AddZeroClass R] (step : ℕ → σ → Bool → σ)
    (charge : ℕ → σ → Bool → R) (layer : ℕ) (state : σ) : List Bool → R
  | [] => 0
  | b :: rest => charge layer state b + run step charge (layer + 1) (step layer state b) rest

/-- Readable state after a prefix, with the same transitions and layer clock as `run`. -/
def stateAfter {σ : Type} (step : ℕ → σ → Bool → σ) (layer : ℕ) (state : σ) : List Bool → σ
  | [] => state
  | b :: rest => stateAfter step (layer + 1) (step layer state b) rest

theorem run_snoc {σ R : Type} [AddMonoid R] (step : ℕ → σ → Bool → σ)
    (w : ℕ → σ → Bool → R) (i : ℕ) (s : σ) (pre : List Bool) (b : Bool) :
    run step w i s (pre ++ [b]) =
      run step w i s pre + w (i + pre.length) (stateAfter step i s pre) b := by
  induction pre generalizing i s with
  | nil => simp [run, stateAfter]
  | cons a rest ih =>
    simp [run, stateAfter, ih, add_assoc, Nat.add_comm 1]

def modThree (_layer : ℕ) (r : Fin 3) (b : Bool) : Fin 3 :=
  ⟨(2 * r.val + b.toNat) % 3, Nat.mod_lt _ (by decide)⟩

def word (u v : Bool) : List Bool := [u, u, v, v, v, v]

def address (bits : List Bool) : ℕ :=
  bits.foldl (fun n b => 2 * n + b.toNat) 0

theorem address_snoc (bits : List Bool) (b : Bool) :
    address (bits ++ [b]) = 2 * address bits + b.toNat := by
  simp [address, List.foldl_append]

theorem address_injective_at_length {xs ys : List Bool}
    (hlen : xs.length = ys.length) (haddr : address xs = address ys) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil => cases ys <;> simp_all
  | append_singleton xs x ih =>
    have decompose := List.eq_nil_or_concat ys
    simp only [List.concat_eq_append] at decompose
    obtain rfl | ⟨ys, y, rfl⟩ := decompose
    · simp at hlen
    · have same_length : xs.length = ys.length := by simpa using hlen
      rw [address_snoc, address_snoc] at haddr
      have same_last : x = y := by
        cases x <;> cases y <;> simp_all [Bool.toNat] <;> omega
      subst y
      exact congrArg (· ++ [x]) (ih same_length (by omega))

def score (w : Charge (Fin 3)) : Table := fun u v => run modThree w 0 0 (word u v)

theorem prefix_merge (u : Bool) : modThree 1 (modThree 0 0 u) u = 0 := by
  cases u <;> decide

theorem score_split (w : Charge (Fin 3)) (u v : Bool) :
    score w u v = (w 0 0 u + w 1 (modThree 0 0 u) u) + run modThree w 2 0 [v, v, v, v] := by
  change w 0 0 u + (w 1 (modThree 0 0 u) u +
    run modThree w 2 (modThree 1 (modThree 0 0 u) u) [v, v, v, v]) = _
  rw [prefix_merge, ← add_assoc]

/-- Project and realize both directions of the additive-table description on the four words. -/
theorem canFit_sixBits_iff (t : Table) (τ : ℝ) :
    (∃ w, Fits t (score w) τ) ↔ CanFit t τ := by
  constructor
  · rintro ⟨w, hw⟩
    let c : Charges :=
      ⟨fun u => w 0 0 u + w 1 (modThree 0 0 u) u,
       fun v => run modThree w 2 0 [v, v, v, v]⟩
    refine ⟨c, ?_⟩
    intro u v
    have decompose : score w u v = c.score u v := score_split w u v
    simpa only [← decompose] using (show |t u v - score w u v| ≤ τ from hw u v)
  · rintro ⟨c, hc⟩
    let w : Charge (Fin 3) := fun layer _ b =>
      match layer with
      | 0 => c.row b
      | 2 => c.col b
      | _ => 0
    refine ⟨w, ?_⟩
    intro u v
    simpa [score, word, run, w, Charges.score] using hc u v

/-- The tagged reader stores the first actual input bit alongside the mod-three state. -/
def taggedStep (layer : ℕ) (s : Fin 3 × Bool) (b : Bool) : Fin 3 × Bool :=
  (modThree layer s.1 b, if layer = 0 then b else s.2)

theorem tagged_sixBits_exact (t : Table) :
    ∃ w : Charge (Fin 3 × Bool), ∀ u v, run taggedStep w 0 (0, false) (word u v) = t u v := by
  refine ⟨fun layer s b => if layer = 2 then t s.2 b else 0, ?_⟩
  intro u v
  simp [word, run, taggedStep]

end Landfall.Reader
