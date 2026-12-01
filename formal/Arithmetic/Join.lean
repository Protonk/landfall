import Arithmetic.Registered

/-! A receiver at the join sees two pulse words. Each word admits every real
completion independently, with phase taken modulo one turn. -/
namespace Landfall.Join

open Pulse

noncomputable def lower (w : List Bool) : ℝ := Reader.address w / (2:ℝ)^w.length
noncomputable def upper (w : List Bool) : ℝ := ((Reader.address w : ℝ)+1) / (2:ℝ)^w.length
def cell (w : List Bool) := Set.Ico (lower w) (upper w)

noncomputable def sumInterval (u v : List Bool) := Set.Ico (lower u + lower v) (upper u + upper v)

private theorem width_pos (w : List Bool) : lower w < upper w := by
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  linarith

private theorem normalized {w : List Bool} {x : ℝ} (hx : x ∈ cell w) : x ∈ Set.Ico 0 1 := by
  have bound : (Reader.address w : ℝ)+1 ≤ 2^w.length := by exact_mod_cast SquareCarry.address_lt w
  exact ⟨(by unfold lower; positivity : 0 ≤ lower w).trans hx.1, hx.2.trans_le
    ((div_le_one (by positivity)).mpr bound)⟩

theorem phaseWord_iff_cell (w : List Bool) (x : ℝ) :
    phaseWord w.length x = w ↔ Int.fract x ∈ cell w := by
  let d := w.length
  have pos : (0:ℝ) < 2^d := by positivity
  have norm : Int.fract x ∈ Set.Ico 0 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  constructor
  · intro eq
    have addr := (word_floor norm d).2
    change Reader.address (phaseWord w.length x) = _ at addr
    rw [eq] at addr
    have bounds := (Nat.floor_eq_iff (mul_nonneg pos.le norm.1)).mp addr.symm
    exact ⟨(div_le_iff₀ pos).mpr (by simpa only [mul_comm] using bounds.1),
      (lt_div_iff₀ pos).mpr (by simpa only [mul_comm] using bounds.2)⟩
  · intro hx
    have same : phaseWord d x = phaseWord d (Int.fract x) := by simp [phaseWord]
    rw [show w.length = d from rfl, same]
    apply phaseWord_of_interval norm _ _ rfl
    exact ⟨by simpa only [mul_comm] using (div_le_iff₀ pos).mp hx.1,
      by simpa only [mul_comm] using (lt_div_iff₀ pos).mp hx.2⟩

/-- The canonical representatives of the two input cells fill the entire
half-open sum interval, even when the two input words have different lengths. -/
theorem sums_fill (u v : List Bool) (s : ℝ) :
    s ∈ sumInterval u v ↔ ∃ x ∈ cell u, ∃ y ∈ cell v, x+y = s := by
  constructor
  · intro hs
    let a := lower u
    let b := upper u
    let c := lower v
    let d := upper v
    have hab : a < b := width_pos u
    have hcd : c < d := width_pos v
    obtain ⟨lo,hi⟩ : a+c ≤ s ∧ s < b+d := hs
    let t := (s-(a+c))/((b-a)+(d-c))
    have den : 0 < (b-a)+(d-c) := by linarith
    have t0 : 0 ≤ t := div_nonneg (by linarith) den.le
    have t1 : t < 1 := (div_lt_one den).mpr (by linarith)
    have point (l r : ℝ) (h : l < r) : l+t*(r-l) ∈ Set.Ico l r :=
      ⟨by linarith [mul_nonneg t0 (sub_nonneg.mpr h.le)],
       by linarith [mul_lt_mul_of_pos_right t1 (sub_pos.mpr h)]⟩
    refine ⟨_, point a b hab, _, point c d hcd, ?_⟩
    have split : t*((b-a)+(d-c)) = s-(a+c) := div_mul_cancel₀ _ den.ne'
    rw [mul_add] at split
    linarith
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨add_le_add hx.1 hy.1, add_lt_add hx.2 hy.2⟩

private theorem split_floor (x y : ℝ) :
    x+y = Int.fract x + Int.fract y + ((⌊x⌋+⌊y⌋ : ℤ) : ℝ) := by
  push_cast
  linarith only [Int.fract_add_floor x, Int.fract_add_floor y]

/-- All possible output phases, including sums wrapping through zero. -/
theorem possible_phases (u v : List Bool) (z : ℝ) :
    (∃ x y : ℝ, phaseWord u.length x = u ∧ phaseWord v.length y = v ∧ Int.fract (x+y) = z) ↔
      z ∈ Int.fract '' sumInterval u v := by
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    refine ⟨Int.fract x + Int.fract y, (sums_fill ..).mpr
      ⟨_, (phaseWord_iff_cell ..).mp hx, _, (phaseWord_iff_cell ..).mp hy, rfl⟩, ?_⟩
    conv_rhs => rw [split_floor x y, Int.fract_add_intCast]
  · rintro ⟨s,hs,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := (sums_fill ..).mp hs
    have gives {w x} (mem : x ∈ cell w) : phaseWord w.length x = w :=
      (phaseWord_iff_cell ..).mpr (by rwa [Int.fract_eq_self.mpr (normalized mem)])
    exact ⟨x,y,gives hx,gives hy,rfl⟩

def Certifies (u v out : List Bool) : Prop :=
  ∀ x y : ℝ, phaseWord u.length x = u → phaseWord v.length y = v → phaseWord out.length (x+y) = out

def CanCertify (u v : List Bool) (k : ℕ) : Prop := ∃ out, out.length = k ∧ Certifies u v out

theorem certifies_iff_cell (u v out : List Bool) :
    Certifies u v out ↔ Int.fract '' sumInterval u v ⊆ cell out := by
  constructor
  · intro certified z hz
    obtain ⟨x,y,hx,hy,rfl⟩ := (possible_phases ..).mpr hz
    exact (phaseWord_iff_cell ..).mp (certified x y hx hy)
  · intro cover x y hx hy
    exact (phaseWord_iff_cell ..).mpr (cover ((possible_phases ..).mp ⟨x,y,hx,hy,rfl⟩))

theorem can_certify_iff (u v : List Bool) (k : ℕ) :
    CanCertify u v k ↔ ∃ out, out.length = k ∧ Int.fract '' sumInterval u v ⊆ cell out := by
  simp only [CanCertify, certifies_iff_cell]

private theorem prefix_observed {u v : List Bool} (pre : u.IsPrefix v) {x : ℝ} (hv : phaseWord v.length x = v) :
    phaseWord u.length x = u := by
  obtain ⟨tail,rfl⟩ := pre
  have le : u.length ≤ (u++tail).length := by simp
  simpa only [phaseWord, take_word _ le, List.take_left] using congrArg (List.take u.length) hv

theorem refine_certificate {u v u' v' : List Bool} {k : ℕ} (left : u.IsPrefix u') (right : v.IsPrefix v')
    (certified : CanCertify u v k) : CanCertify u' v' k := by
  obtain ⟨out,len,sound⟩ := certified
  exact ⟨out,len,fun x y hx hy => sound x y (prefix_observed left hx) (prefix_observed right hy)⟩

/-- At a common input depth the two discarded fractional remainders supply
one carry to the retained address. Equality on the diagonal takes the upper cell. -/
noncomputable def carry (m : ℕ) (x y : ℝ) : ℕ :=
  if 1 ≤ Int.fract ((2:ℝ)^m*x) + Int.fract ((2:ℝ)^m*y) then 1 else 0

theorem address_add (m : ℕ) (x y : ℝ) :
    Reader.address (phaseWord m (x+y)) =
      (Reader.address (phaseWord m x) + Reader.address (phaseWord m y) + carry m x y) % 2^m := by
  let a := (2:ℝ)^m*x
  let b := (2:ℝ)^m*y
  have tailFloor : ⌊Int.fract a + Int.fract b⌋ = (carry m x y : ℤ) := by
    unfold carry
    change ⌊Int.fract a + Int.fract b⌋ = ((if 1 ≤ Int.fract a + Int.fract b then 1 else 0 : ℕ) : ℤ)
    split <;> rw [Int.floor_eq_iff] <;> push_cast <;>
      constructor <;> linarith [Int.fract_nonneg a, Int.fract_nonneg b, Int.fract_lt_one a, Int.fract_lt_one b]
  have floorSum : ⌊a+b⌋ = ⌊a⌋ + ⌊b⌋ + (carry m x y : ℤ) := by
    rw [split_floor a b, Int.floor_add_intCast, tailFloor, add_comm]
  have mods (i j c n : ℤ) : (i+j+c)%n = (i%n+j%n+c)%n := by
    rw [← Int.emod_add_emod (i+j) n c, Int.add_emod i j n, Int.emod_add_emod]
  have eq : (Reader.address (phaseWord m (x+y)) : ℤ) =
      ((Reader.address (phaseWord m x) : ℤ) + Reader.address (phaseWord m y) + carry m x y) % (2:ℤ)^m := by
    rw [Registered.address_mod, Registered.address_mod, Registered.address_mod, mul_add, floorSum]
    exact mods ..
  exact_mod_cast eq

end Landfall.Join
