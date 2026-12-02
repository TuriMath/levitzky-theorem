import Mathlib
import Theorems.LevitzkyTheorem.A
import Theorems.LevitzkyTheorem.B

/-!
# Levitzky's theorem: statements A and B are equivalent (Euler)

Matching only: the two sides are translated into each other (ACC on right-ideal sets versus
`IsNoetherian Rᵐᵒᵖ R`; ideal sets versus `Submodule`s); neither statement is proved here.
-/

namespace TuriMath.LevitzkyTheorem

universe u

variable {R : Type u} [Ring R]

/-- A set that is a right ideal in B's sense gives a `Submodule Rᵐᵒᵖ R` with the same carrier. -/
def rightSub (S : Set R) (h : B.IsRightIdeal S) : Submodule Rᵐᵒᵖ R where
  carrier := S
  add_mem' := fun {a b} ha hb => h.2.1 a b ha hb
  zero_mem' := h.1
  smul_mem' := fun c x hx => by
    simpa [MulOpposite.smul_eq_mul_unop] using h.2.2 x c.unop hx

/-- Likewise for left ideals. -/
def leftSub (S : Set R) (h : B.IsLeftIdeal S) : Submodule R R where
  carrier := S
  add_mem' := fun {a b} ha hb => h.2.1 a b ha hb
  zero_mem' := h.1
  smul_mem' := fun c x hx => by simpa using h.2.2 x c hx

theorem rightIdeal_of_sub (I : Submodule Rᵐᵒᵖ R) : B.IsRightIdeal (I : Set R) :=
  ⟨I.zero_mem, fun a b ha hb => I.add_mem ha hb, fun a r ha => by
    simpa [MulOpposite.smul_eq_mul_unop] using I.smul_mem (MulOpposite.op r) ha⟩

theorem leftIdeal_of_sub (I : Submodule R R) : B.IsLeftIdeal (I : Set R) :=
  ⟨I.zero_mem, fun a b ha hb => I.add_mem ha hb, fun a r ha => by
    simpa using I.smul_mem r ha⟩

theorem noeth_of_right (h : B.RightNoetherian R) : IsNoetherian Rᵐᵒᵖ R := by
  rw [← monotone_stabilizes_iff_noetherian]
  intro f
  obtain ⟨N, hN⟩ := h (fun n => (f n : Set R)) (fun n => rightIdeal_of_sub (f n))
    (fun n => f.monotone (Nat.le_succ n))
  exact ⟨N, fun m hm => (SetLike.coe_injective (hN m hm)).symm⟩

theorem right_of_noeth (h : IsNoetherian Rᵐᵒᵖ R) : B.RightNoetherian R := by
  intro I hI hmono
  have := (monotone_stabilizes_iff_noetherian (R := Rᵐᵒᵖ) (M := R)).mpr h
    ⟨fun n => rightSub (I n) (hI n), monotone_nat_of_le_succ fun n x hx => hmono n hx⟩
  obtain ⟨N, hN⟩ := this
  refine ⟨N, fun n hn => ?_⟩
  have := congrArg (fun K : Submodule Rᵐᵒᵖ R => (K : Set R)) (hN n hn)
  exact this.symm

theorem equiv : A.Statement.{u} ↔ B.Statement.{u} := by
  constructor
  · intro hA R _ hR S hS hnil
    haveI := noeth_of_right hR
    obtain ⟨hr, hl⟩ := hA R
    rcases hS with h | h
    · exact hr (rightSub S h) hnil
    · exact hl (leftSub S h) hnil
  · intro hB R _ hN
    haveI := hN
    have hR := right_of_noeth hN
    exact ⟨fun I hI => hB R hR I (Or.inl (rightIdeal_of_sub I)) hI,
      fun J hJ => hB R hR J (Or.inr (leftIdeal_of_sub J)) hJ⟩

end TuriMath.LevitzkyTheorem
