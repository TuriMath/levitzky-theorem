import Mathlib

/-!
# Levitzky's theorem — statement A (Noether)

Source (Lam, *A First Course in Noncommutative Rings*, 2nd ed., Thm 10.30):
> Let *R* be a right Noetherian ring. Then every nil one-sided ideal of *R* is nilpotent.
-/

namespace TuriMath.LevitzkyTheorem.A

universe u

/-- A subset `S` of a ring is *nil*: every element of `S` is nilpotent. -/
def IsNilSet {R : Type u} [Ring R] (S : Set R) : Prop :=
  ∀ x ∈ S, IsNilpotent x

/-- A subset `S` of a ring is *nilpotent*: for some `n ≥ 1`, every product `x₁ x₂ ⋯ xₙ`
of `n` elements of `S` (in that order) is `0`. For a one-sided ideal `I` this is exactly
`Iⁿ = 0`, since `Iⁿ` is the additive span of such products. -/
def IsNilpotentSet {R : Type u} [Ring R] (S : Set R) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : Fin n → R, (∀ i, x i ∈ S) → (List.ofFn x).prod = 0

/-- **Levitzky's theorem.**

Source → Lean, one line each:
* "Let *R* be a ring" → `R : Type u` with `[Ring R]`: associative, with `1`, not assumed
  commutative.
* "right Noetherian" → `[IsNoetherian Rᵐᵒᵖ R]`: `R` is Noetherian as a module over `Rᵐᵒᵖ`, where
  `MulOpposite.op r • x = x * r` (Mathlib's `Semiring.toOppositeModule`), i.e. as a right
  `R`-module over itself; ACC on right ideals. (Not `IsNoetherianRing R`, which is left.)
* "one-sided ideal" → both cases, conjoined:
  - right ideal: `I : Submodule Rᵐᵒᵖ R` (closed under `+` and right multiplication);
  - left ideal: `J : Submodule R R` (Mathlib's `Ideal R`; closed under left multiplication).
* "nil" → `IsNilSet`: every element is nilpotent (`IsNilpotent x`, i.e. `x ^ k = 0` for some `k`).
* "is nilpotent" → `IsNilpotentSet`: some `n ≥ 1` with every product of `n` elements of the
  ideal equal to `0` (i.e. `Iⁿ = 0`).
* "every" → universal quantification over all such ideals and all such rings `R`. -/
def Statement : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherian Rᵐᵒᵖ R],
    (∀ I : Submodule Rᵐᵒᵖ R, IsNilSet (I : Set R) → IsNilpotentSet (I : Set R)) ∧
    (∀ J : Submodule R R, IsNilSet (J : Set R) → IsNilpotentSet (J : Set R))

/-! ## Sanity section

The hypotheses (a ring, right Noetherian, a nil right ideal, a nil left ideal) can all hold at
once, with nonzero nil ideals: in `R = ZMod 4` (finite, hence Noetherian on either side) the set
`{x | 2 * x = 0} = {0, 2}` is both a right and a left ideal, nonzero, and nil. -/

/-- `{0, 2} ⊆ ZMod 4` as a right ideal. -/
def sanityRight : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4) where
  carrier := {x | 2 * x = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, MulOpposite.smul_eq_mul_unop] at *
    rw [← mul_assoc, hx, zero_mul]

/-- `{0, 2} ⊆ ZMod 4` as a left ideal. -/
def sanityLeft : Submodule (ZMod 4) (ZMod 4) where
  carrier := {x | 2 * x = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, smul_eq_mul] at *
    rw [mul_left_comm, hx, mul_zero]

/-- Every `x` with `2 * x = 0` in `ZMod 4` satisfies `x ^ 2 = 0`. -/
theorem sanity_sq : ∀ x : ZMod 4, 2 * x = 0 → x ^ 2 = 0 := by decide

/-- All hypotheses hold simultaneously, with nonzero nil ideals on both sides. -/
example :
    IsNoetherian (ZMod 4)ᵐᵒᵖ (ZMod 4) ∧
    IsNilSet ((sanityRight : Submodule (ZMod 4)ᵐᵒᵖ (ZMod 4)) : Set (ZMod 4)) ∧
    sanityRight ≠ ⊥ ∧
    IsNilSet ((sanityLeft : Submodule (ZMod 4) (ZMod 4)) : Set (ZMod 4)) ∧
    sanityLeft ≠ ⊥ := by
  refine ⟨inferInstance, fun x hx => ⟨2, sanity_sq x hx⟩, ?_,
    fun x hx => ⟨2, sanity_sq x hx⟩, ?_⟩
  · intro h
    have h2 : (2 : ZMod 4) ∈ sanityRight := by show (2 : ZMod 4) * 2 = 0; decide
    rw [h, Submodule.mem_bot] at h2
    exact absurd h2 (by decide)
  · intro h
    have h2 : (2 : ZMod 4) ∈ sanityLeft := by show (2 : ZMod 4) * 2 = 0; decide
    rw [h, Submodule.mem_bot] at h2
    exact absurd h2 (by decide)

/-- The noncommutative setting is genuinely covered: a noncommutative finite ring is
right Noetherian, so `Statement` is not vacuous beyond commutative rings. -/
example : IsNoetherian (Matrix (Fin 2) (Fin 2) (ZMod 2))ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  inferInstance

/-- `IsNilpotentSet` is not trivially true: `{1}` in `ℤ` is not nilpotent. -/
example : ¬ IsNilpotentSet ({1} : Set ℤ) := by
  rintro ⟨n, -, h⟩
  have := h (fun _ => 1) (fun _ => rfl)
  simp at this

end TuriMath.LevitzkyTheorem.A
