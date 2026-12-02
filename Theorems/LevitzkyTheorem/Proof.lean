import Mathlib
import Theorems.LevitzkyTheorem.A
import Theorems.LevitzkyTheorem.Equiv

/-!
# Levitzky's theorem: proof (Euler)

Proof plan (Herstein / Utumi style, no quotient rings).
Let `N` be a maximal nilpotent two-sided ideal (exists by right Noetherianity).
1. `semi`: if `a x a ∈ N` for all `x` then `a ∈ N` (else `RaR + N` is a bigger nilpotent ideal).
2. A nil right ideal `A` lies in `N`: otherwise pick `a ∈ A \ N` with `{y | a y ∈ N}` maximal;
   for `a x a ∉ N` we get `a y' ∈ N ← (a x a) y' ∈ N`, iterate with `(a x)^m = 0` to get `a ∈ N`;
   so `a x a ∈ N` for all `x`, hence `a ∈ N` by 1, contradiction.
3. A nil left ideal `L`: for `x ∈ L`, `x R` is a nil right ideal, so `x ∈ N`.
-/

namespace TuriMath.LevitzkyTheorem.Proof

universe u

variable {R : Type u} [Ring R]

/-- left-to-right product of the first `n` terms. -/
def pr (x : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => pr x n * x n

theorem pr_add (x : ℕ → R) (a b : ℕ) :
    pr x (a + b) = pr x a * pr (fun i => x (a + i)) b := by
  induction b with
  | zero => simp [pr]
  | succ b ih =>
    show pr x (a + b) * x (a + b) = _
    rw [ih, mul_assoc]; rfl

/-- all products of `n` elements of `S` lie in `K`. -/
def NilIn (S K : Set R) (n : ℕ) : Prop := ∀ x : ℕ → R, (∀ i, x i ∈ S) → pr x n ∈ K

theorem NilIn.mono {S S' K : Set R} {n : ℕ} (h : NilIn S K n) (hS : S' ⊆ S) : NilIn S' K n :=
  fun x hx => h x fun i => hS (hx i)

theorem NilIn.trans {J K L : Set R} {a b : ℕ} (hJ : NilIn J K a) (hK : NilIn K L b) :
    NilIn J L (b * a) := by
  intro x hx
  have key : ∀ b, pr x (b * a) = pr (fun j => pr (fun i => x (j * a + i)) a) b := by
    intro b
    induction b with
    | zero => simp [pr]
    | succ b ih => rw [Nat.succ_mul, pr_add, ih]; rfl
  rw [key]
  exact hK _ fun j => hJ _ fun i => hx _

theorem ofFn_prod (n : ℕ) (y : ℕ → R) : (List.ofFn (fun i : Fin n => y i)).prod = pr y n := by
  induction n with
  | zero => simp [pr]
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat]
    simp only [Fin.coe_castSucc, Fin.val_last] at *
    rw [ih]; rfl


/-- a right ideal that is also closed under left multiplication (two-sided ideal). -/
def LeftClosed (N : Submodule Rᵐᵒᵖ R) : Prop := ∀ r x, x ∈ N → r * x ∈ N

theorem mem_mul_right {N : Submodule Rᵐᵒᵖ R} {x : R} (hx : x ∈ N) (s : R) : x * s ∈ N := by
  simpa [MulOpposite.smul_eq_mul_unop] using N.smul_mem (MulOpposite.op s) hx

/-- Ideals closed on the left, nilpotent: the family in which `N` is maximal. -/
def Good (I : Submodule Rᵐᵒᵖ R) : Prop := LeftClosed I ∧ ∃ q, NilIn (I : Set R) {0} q

theorem semi (N : Submodule Rᵐᵒᵖ R) (hL : LeftClosed N) (p : ℕ) (hp : NilIn (N : Set R) {0} p)
    (hmax : ∀ I : Submodule Rᵐᵒᵖ R, Good I → ¬ N < I) (a : R) (h : ∀ x, a * x * a ∈ N) :
    a ∈ N := by
  set T : Submodule Rᵐᵒᵖ R := Submodule.span Rᵐᵒᵖ {z | ∃ r, z = r * a} with hTdef
  have haa : a * a ∈ N := by simpa using h 1
  -- C: u * t * a ∈ N
  have C : ∀ u ∈ T, ∀ t, u * t * a ∈ N := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, rfl⟩ := hz
      intro t
      have := hL r _ (by simpa [mul_assoc] using h t)
      simpa [mul_assoc] using this
    | zero => intro t; simp
    | add x y _ _ hx hy => intro t; rw [add_mul, add_mul]; exact N.add_mem (hx t) (hy t)
    | smul c x _ hx =>
      intro t
      simpa [MulOpposite.smul_eq_mul_unop, mul_assoc] using hx (c.unop * t)
  -- D: z * y ∈ N for y ∈ N
  have D : ∀ z ∈ T, ∀ y ∈ N, z * y ∈ N := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, rfl⟩ := hz
      intro y hy
      simpa [mul_assoc] using hL r _ (hL a _ hy)
    | zero => intro y hy; simp
    | add x y _ _ hx hy' => intro w hw; rw [add_mul]; exact N.add_mem (hx w hw) (hy' w hw)
    | smul c x _ hx =>
      intro y hy
      simpa [MulOpposite.smul_eq_mul_unop, mul_assoc] using hx (c.unop * y) (hL _ _ hy)
  have TT : ∀ u ∈ T, ∀ v ∈ T, u * v ∈ N := by
    intro u hu v hv
    induction hv using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, rfl⟩ := hz
      simpa [mul_assoc] using C u hu r
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact N.add_mem hx hy
    | smul c x _ hx =>
      simpa [MulOpposite.smul_eq_mul_unop, mul_assoc] using mem_mul_right hx c.unop
  have TL : ∀ r, ∀ z ∈ T, r * z ∈ T := by
    intro r z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, rfl⟩ := hz
      exact Submodule.subset_span ⟨r * s, by simp [mul_assoc]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact T.add_mem hx hy
    | smul c x _ hx =>
      simpa [MulOpposite.smul_eq_mul_unop, mul_assoc] using T.smul_mem c hx
  set J : Submodule Rᵐᵒᵖ R := N ⊔ T with hJ
  have hJL : LeftClosed J := by
    intro r x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add]
    exact J.add_mem (Submodule.mem_sup_left (hL r y hy)) (Submodule.mem_sup_right (TL r z hz))
  have hJ2 : NilIn (J : Set R) (N : Set R) 2 := by
    intro x hx
    have h0 := hx 0
    have h1 := hx 1
    obtain ⟨y0, hy0, z0, hz0, e0⟩ := Submodule.mem_sup.mp h0
    obtain ⟨y1, hy1, z1, hz1, e1⟩ := Submodule.mem_sup.mp h1
    have : pr x 2 = x 0 * x 1 := by simp [pr]
    rw [this, ← e0, ← e1, add_mul, mul_add, mul_add]
    refine N.add_mem (N.add_mem (mem_mul_right hy0 _) (mem_mul_right hy0 _))
      (N.add_mem (D z0 hz0 y1 hy1) (TT z0 hz0 z1 hz1))
  have hJg : Good J := by
    refine ⟨hJL, p * 2, ?_⟩
    exact hJ2.trans hp
  have hNJ : N ≤ J := le_sup_left
  have heq : J = N := by
    by_contra hne
    exact hmax J hJg (lt_of_le_of_ne hNJ (Ne.symm hne))
  have : a ∈ J := Submodule.mem_sup_right (Submodule.subset_span ⟨1, by simp⟩)
  rwa [heq] at this


/-- `{y | a y ∈ N}` as a right ideal. -/
def rann (N : Submodule Rᵐᵒᵖ R) (a : R) : Submodule Rᵐᵒᵖ R where
  carrier := {y | a * y ∈ N}
  add_mem' := by
    intro y z hy hz
    simp only [Set.mem_setOf_eq] at *
    rw [mul_add]; exact N.add_mem hy hz
  zero_mem' := by simp
  smul_mem' := by
    intro c y hy
    simp only [Set.mem_setOf_eq, MulOpposite.smul_eq_mul_unop] at *
    rw [← mul_assoc]; exact mem_mul_right hy _

theorem nil_right_le [IsNoetherian Rᵐᵒᵖ R] (N : Submodule Rᵐᵒᵖ R) (hL : LeftClosed N) (p : ℕ)
    (hp : NilIn (N : Set R) {0} p) (hmax : ∀ I : Submodule Rᵐᵒᵖ R, Good I → ¬ N < I)
    (A : Submodule Rᵐᵒᵖ R) (hA : ∀ x ∈ A, IsNilpotent x) : A ≤ N := by
  by_contra hne
  obtain ⟨a, haA, haN⟩ := SetLike.not_le_iff_exists.mp hne
  obtain ⟨K0, ⟨a, haA, haN, rfl⟩, hK0⟩ := (set_has_maximal_iff_noetherian (R := Rᵐᵒᵖ) (M := R)).mpr
    inferInstance {K | ∃ a ∈ A, a ∉ N ∧ K = rann N a} ⟨_, a, haA, haN, rfl⟩
  have hall : ∀ x, a * x * a ∈ N := by
    intro x
    by_contra hx
    have hA' : a * x * a ∈ A := by simpa [mul_assoc] using mem_mul_right haA (x * a)
    have hle : rann N a ≤ rann N (a * x * a) := by
      intro y hy
      have hy' : a * y ∈ N := hy
      show a * x * a * y ∈ N
      have : a * x * a * y = a * (x * (a * y)) := by simp [mul_assoc]
      rw [this]; exact hL a _ (hL x _ hy')
    have hge : rann N (a * x * a) ≤ rann N a := by
      by_contra hnot
      exact hK0 (rann N (a * x * a)) ⟨a * x * a, hA', hx, rfl⟩ (lt_of_le_not_ge hle hnot)
    have P : ∀ y, a * x * a * y ∈ N → a * y ∈ N := fun y hy => hge hy
    have haxA : a * x ∈ A := by simpa using mem_mul_right haA x
    obtain ⟨m, hm⟩ := hA (a * x) haxA
    have Q : ∀ k y, (a * x) ^ k * a * y ∈ N → a * y ∈ N := by
      intro k
      induction k with
      | zero => intro y hy; simpa using hy
      | succ k ih =>
        intro y hy
        have e : (a * x) ^ (k + 1) * a * y = (a * x) ^ k * a * (x * a * y) := by
          simp [pow_succ, mul_assoc]
        rw [e] at hy
        have h1 := ih _ hy
        apply P
        simpa [mul_assoc] using h1
    have := Q m 1 (by simp [hm])
    exact haN (by simpa using this)
  exact haN (semi N hL p hp hmax a hall)

theorem pow_mul_succ' (x r : R) (k : ℕ) : (x * r) ^ (k + 1) = x * (r * x) ^ k * r := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, pow_succ (r * x) k]; simp [mul_assoc]

theorem nil_left_le [IsNoetherian Rᵐᵒᵖ R] (N : Submodule Rᵐᵒᵖ R) (hL : LeftClosed N) (p : ℕ)
    (hp : NilIn (N : Set R) {0} p) (hmax : ∀ I : Submodule Rᵐᵒᵖ R, Good I → ¬ N < I)
    (L : Submodule R R) (hLn : ∀ x ∈ L, IsNilpotent x) : (L : Set R) ⊆ N := by
  intro x hx
  have hle := nil_right_le N hL p hp hmax (Submodule.span Rᵐᵒᵖ {x}) (by
    intro z hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨k, hk⟩ := hLn (c.unop • x) (by simpa using L.smul_mem c.unop hx)
    refine ⟨k + 1, ?_⟩
    have e : c • x = x * c.unop := by simp [MulOpposite.smul_eq_mul_unop]
    have e2 : c.unop • x = c.unop * x := rfl
    rw [e, pow_mul_succ']
    rw [e2] at hk
    simp [hk])
  exact hle (Submodule.subset_span rfl)

theorem toNilpotentSet (N : Submodule Rᵐᵒᵖ R) {S : Set R} (hS : S ⊆ N) (p : ℕ)
    (hp : NilIn (N : Set R) {0} p) : TuriMath.LevitzkyTheorem.A.IsNilpotentSet S := by
  refine ⟨p + 1, Nat.succ_pos _, fun x hx => ?_⟩
  let y : ℕ → R := fun i => if h : i < p + 1 then x ⟨i, h⟩ else 0
  have e : List.ofFn x = List.ofFn (fun i : Fin (p + 1) => y i) := by
    congr 1; funext i; simp only [y, dif_pos i.isLt]
  have hy : ∀ i, y i ∈ (N : Set R) := by
    intro i
    simp only [y]
    split_ifs
    · exact hS (hx _)
    · exact N.zero_mem
  rw [e, ofFn_prod]
  have := hp y hy
  simp only [Set.mem_singleton_iff] at this
  show pr y p * y p = 0
  rw [this, zero_mul]

theorem main_aux (R : Type u) [Ring R] [IsNoetherian Rᵐᵒᵖ R] :
    (∀ I : Submodule Rᵐᵒᵖ R, TuriMath.LevitzkyTheorem.A.IsNilSet (I : Set R) →
      TuriMath.LevitzkyTheorem.A.IsNilpotentSet (I : Set R)) ∧
    (∀ J : Submodule R R, TuriMath.LevitzkyTheorem.A.IsNilSet (J : Set R) →
      TuriMath.LevitzkyTheorem.A.IsNilpotentSet (J : Set R)) := by
  have hbot : Good (⊥ : Submodule Rᵐᵒᵖ R) := by
    refine ⟨fun r x hx => ?_, 1, fun x hx => ?_⟩
    · have : x = 0 := by simpa using hx
      simp [this]
    · simp [pr, show x 0 = 0 by simpa using hx 0]
  obtain ⟨N, hN, hmax⟩ := (set_has_maximal_iff_noetherian (R := Rᵐᵒᵖ) (M := R)).mpr
    inferInstance {I | Good I} ⟨_, hbot⟩
  obtain ⟨hL, p, hp⟩ := hN
  refine ⟨fun I hI => toNilpotentSet N ?_ p hp, fun J hJ => toNilpotentSet N ?_ p hp⟩
  · exact nil_right_le N hL p hp hmax I hI
  · exact nil_left_le N hL p hp hmax J hJ

end TuriMath.LevitzkyTheorem.Proof

/-- **Levitzky's theorem.** -/
theorem TuriMath.LevitzkyTheorem.main : TuriMath.LevitzkyTheorem.A.Statement :=
  fun R _ _ => TuriMath.LevitzkyTheorem.Proof.main_aux R
