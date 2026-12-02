import Mathlib

/-!
# Levitzky's theorem: statement B (Gauss, blind to A)

Source (Lam, *A First Course in Noncommutative Rings*, 2nd ed., Thm 10.30):
> Let *R* be a right Noetherian ring. Then every nil one-sided ideal of *R* is nilpotent.

This version is deliberately elementary: one-sided ideals are plain subsets of `R` with closure
conditions, right Noetherian is the ascending chain condition on such subsets, and "nilpotent"
is "every product of `n` elements of the ideal is zero".

Mapping, source → Lean:
* "Let R be a … ring" → `∀ (R : Type u) [Ring R]` (associative, with 1, not necessarily commutative).
* "right Noetherian" → `RightNoetherian R`: every chain `I 0 ⊆ I 1 ⊆ …` of right ideals is
  eventually constant (ACC on right ideals).
* "one-sided ideal" → `IsRightIdeal S ∨ IsLeftIdeal S`, sets closed under `0`, `+`, and
  multiplication by ring elements on the right (resp. left). Closure under negation follows from
  multiplying by `-1`, so these are exactly the right (left) ideals.
* "nil" → `IsNil S`: every `x ∈ S` has `x ^ k = 0` for some `k`.
* "is nilpotent" → `IsNilpotentSet S`: there is `n ≥ 1` such that `a₁ a₂ ⋯ aₙ = 0` whenever all
  `aᵢ ∈ S`. Since `Sⁿ` is additively spanned by such products, this is `Sⁿ = 0`.
-/

universe u

namespace TuriMath.LevitzkyTheorem.B

/-- `S` is a right ideal of `R`: contains `0`, closed under `+`, and `a ∈ S → a * r ∈ S`. -/
def IsRightIdeal {R : Type u} [Ring R] (S : Set R) : Prop :=
  (0 : R) ∈ S ∧ (∀ a b, a ∈ S → b ∈ S → a + b ∈ S) ∧ ∀ a r, a ∈ S → a * r ∈ S

/-- `S` is a left ideal of `R`: contains `0`, closed under `+`, and `a ∈ S → r * a ∈ S`. -/
def IsLeftIdeal {R : Type u} [Ring R] (S : Set R) : Prop :=
  (0 : R) ∈ S ∧ (∀ a b, a ∈ S → b ∈ S → a + b ∈ S) ∧ ∀ a r, a ∈ S → r * a ∈ S

/-- Right Noetherian: ascending chain condition on right ideals. -/
def RightNoetherian (R : Type u) [Ring R] : Prop :=
  ∀ I : ℕ → Set R, (∀ n, IsRightIdeal (I n)) → (∀ n, I n ⊆ I (n + 1)) →
    ∃ N, ∀ n, N ≤ n → I n = I N

/-- Nil: every element is nilpotent. -/
def IsNil {R : Type u} [Ring R] (S : Set R) : Prop :=
  ∀ x ∈ S, ∃ k : ℕ, x ^ k = 0

/-- Nilpotent: for some `n ≥ 1`, every product of `n` elements of `S` is zero. -/
def IsNilpotentSet {R : Type u} [Ring R] (S : Set R) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ a : Fin n → R, (∀ i, a i ∈ S) → (List.ofFn a).prod = 0

/-- Levitzky: in a right Noetherian ring every nil one-sided ideal is nilpotent. -/
def Statement : Prop :=
  ∀ (R : Type u) [Ring R], RightNoetherian R →
    ∀ S : Set R, (IsRightIdeal S ∨ IsLeftIdeal S) → IsNil S → IsNilpotentSet S

/-! ## Sanity section -/

/-- The hypotheses can all hold at once: in `ℤ` (Noetherian), the zero ideal is a nil right ideal. -/
example : IsRightIdeal ({0} : Set ℤ) ∧ IsNil ({0} : Set ℤ) := by
  refine ⟨⟨rfl, ?_, ?_⟩, ?_⟩
  · rintro a b rfl rfl; simp
  · rintro a r rfl; simp
  · rintro x rfl; exact ⟨1, by simp⟩

/-- `ℤ` satisfies `RightNoetherian` (via Mathlib's Noetherian `ℤ`): the hypothesis is satisfiable. -/
example : RightNoetherian ℤ := by
  intro I hI hmono
  let J : ℕ → Ideal ℤ := fun n =>
    { carrier := I n
      add_mem' := fun ha hb => (hI n).2.1 _ _ ha hb
      zero_mem' := (hI n).1
      smul_mem' := fun c x hx => by
        simpa [smul_eq_mul, mul_comm] using (hI n).2.2 x c hx }
  have hJ : Monotone J := monotone_nat_of_le_succ fun n x hx => hmono n hx
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance) ⟨J, hJ⟩
  refine ⟨N, fun n hn => ?_⟩
  have := congrArg (fun K : Ideal ℤ => (K : Set ℤ)) (hN n hn)
  exact this.symm

/-- Concrete case: in `ZMod 4`, `S = {0, 2}` is a nil ideal (`2 ^ 2 = 4 = 0`), and it is
nilpotent with `n = 2`: `0·0 = 0·2 = 2·0 = 0` and `2·2 = 4 = 0`. -/
example : IsNil ({0, 2} : Set (ZMod 4)) := by
  rintro x (rfl | rfl)
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩

example : IsNilpotentSet ({0, 2} : Set (ZMod 4)) := by
  refine ⟨2, by norm_num, fun a ha => ?_⟩
  have h0 := ha 0
  have h1 := ha 1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0 h1
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, Fin.succ_zero_eq_one]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> decide

/-- Concrete non-case: in `ZMod 4` the whole ring is not nil, since `1 ^ k = 1 ≠ 0`. The
nil hypothesis is doing real work. -/
example : ¬ IsNil (Set.univ : Set (ZMod 4)) := by
  intro h
  obtain ⟨k, hk⟩ := h 1 trivial
  simp at hk
  exact absurd hk (by decide)

/-- `{0, 2}` in `ZMod 4` is also a left ideal (and right): it is a genuine one-sided ideal. -/
example : IsLeftIdeal ({0, 2} : Set (ZMod 4)) := by
  refine ⟨by simp, ?_, ?_⟩ <;> decide

end TuriMath.LevitzkyTheorem.B
