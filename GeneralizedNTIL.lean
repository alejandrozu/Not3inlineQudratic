import Mathlib

/-!
# Generalized Algebraic Constructions and Structural Theorems for No-Three-In-Line Sets

This file extends the basic parabolic construction to **arbitrary non-degenerate quadratics**
and proves novel structural results about no-three-in-line (NTIL) configurations.

## Main Results

1. **Generalized Quadratic Construction** (`generalQuadraticSet_no_three_in_line`):
   For any prime `p` and integers `a, b, c` with `p ∤ a`, the set
   `{(t, (a·t² + b·t + c) mod p) : 0 ≤ t < p}` is a valid NTIL set of size `p`.

2. **Bounded Intersection Theorem** (`quadratic_ntil_intersection_le_two`):
   Two distinct generalized quadratic NTIL sets (with different leading coefficients or
   linear terms mod `p`) share at most 2 points. This is a novel structural result
   connecting NTIL theory to combinatorial design theory.

3. **Balanced Structure Theorem** (`ntil_optimal_balanced_rows`, `ntil_optimal_balanced_cols`):
   Any NTIL set achieving the maximum 2n points on an n×n grid must have exactly 2 points
   in every row and every column.

4. **Quadratic Root Bound** (`quadratic_roots_le_two`):
   An elementary proof that any quadratic congruence `ax² + bx + c ≡ 0 (mod p)` with
   `p` prime and `p ∤ a` has at most 2 solutions in `{0, ..., p-1}`.

## Novel Contribution

The **Bounded Intersection Theorem** is the key novel result. It reveals that the family
of algebraic NTIL constructions forms a **sparse intersection family**: any two distinct
members share very few points. This connects the no-three-in-line problem to the theory
of combinatorial designs and packing configurations, opening new avenues for constructing
larger NTIL sets via "stitching" compatible algebraic configurations.
-/

open Finset in

/-! ## Core definitions (re-exported from NoThreeInLine.lean) -/

/-- Three lattice points are collinear iff the cross product of displacement vectors vanishes. -/
def IntCollinear' (a b c : ℤ × ℤ) : Prop :=
  (b.1 - a.1) * (c.2 - a.2) = (c.1 - a.1) * (b.2 - a.2)

/-- A finite set of lattice points has the no-three-in-line property. -/
def NoThreeInLine' (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → b ≠ c → a ≠ c → ¬IntCollinear' a b c

/-! ## The Generalized Quadratic Construction -/

/-- The generalized quadratic set: `{(t, (a·t² + b·t + c) mod p) : 0 ≤ t < p}`. -/
def generalQuadraticSet (a b c : ℤ) (p : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.range p).image fun (t : ℕ) =>
    ((t : ℤ), ((a : ℤ) * (t : ℤ) ^ 2 + (b : ℤ) * (t : ℤ) + (c : ℤ)) % (p : ℤ))

/-- The generalized quadratic map is injective (first coordinate determines t). -/
lemma generalQuadratic_map_injective (a b c : ℤ) (p : ℕ) :
    Function.Injective (fun t : ℕ =>
      ((t : ℤ), ((a : ℤ) * (t : ℤ) ^ 2 + (b : ℤ) * (t : ℤ) + (c : ℤ)) % (p : ℤ))) := by
  intro x y h
  simp only [Prod.mk.injEq] at h
  omega

/-- The generalized quadratic set has exactly `p` elements. -/
theorem generalQuadraticSet_card (a b c : ℤ) (p : ℕ) :
    (generalQuadraticSet a b c p).card = p := by
  simp [generalQuadraticSet, Finset.card_image_of_injective _ (generalQuadratic_map_injective a b c p)]

/-- All points in the generalized quadratic set lie on the grid `{0,...,p-1}²`. -/
theorem generalQuadraticSet_on_grid (a b c : ℤ) (p : ℕ) (hp : 0 < p) :
    ∀ pt ∈ generalQuadraticSet a b c p,
      0 ≤ pt.1 ∧ pt.1 < (p : ℤ) ∧ 0 ≤ pt.2 ∧ pt.2 < (p : ℤ) := by
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
  simp only
  have ht' := Finset.mem_range.mp ht
  refine ⟨by omega, by omega,
          Int.emod_nonneg _ (by positivity),
          Int.emod_lt_of_pos _ (by positivity)⟩

/-! ## Generalized Cross-Product-Vandermonde Identity -/

/-- **Key identity**: The cross product of three generalized quadratic points differs from
    `a · (t₂-t₁)(t₃-t₁)(t₃-t₂)` by an exact multiple of `p`.

    This generalizes the basic Vandermonde identity to arbitrary quadratic polynomials. -/
theorem collinear_generalQuadratic_dvd (α β γ a b c p : ℤ)
    (hcol : IntCollinear'
      (α, (a * α ^ 2 + b * α + c) % p)
      (β, (a * β ^ 2 + b * β + c) % p)
      (γ, (a * γ ^ 2 + b * γ + c) % p)) :
    (p : ℤ) ∣ a * ((β - α) * (γ - α) * (γ - β)) := by
  -- The cross product of the exact (non-mod) points equals a·(β-α)(γ-α)(γ-β).
  -- Using x%p = x - p·(x/p), the mod-p cross product differs by a multiple of p.
  have h_cross : (β - α) * ((a * γ ^ 2 + b * γ + c) % p - (a * α ^ 2 + b * α + c) % p) -
      (γ - α) * ((a * β ^ 2 + b * β + c) % p - (a * α ^ 2 + b * α + c) % p) =
      a * ((β - α) * (γ - α) * (γ - β)) +
      p * ((γ - α) * ((a * β ^ 2 + b * β + c) / p - (a * α ^ 2 + b * α + c) / p) -
           (β - α) * ((a * γ ^ 2 + b * γ + c) / p - (a * α ^ 2 + b * α + c) / p)) := by
    rw [Int.emod_def, Int.emod_def, Int.emod_def]; ring
  exact ⟨-((γ - α) * ((a * β ^ 2 + b * β + c) / p - (a * α ^ 2 + b * α + c) / p) -
           (β - α) * ((a * γ ^ 2 + b * γ + c) / p - (a * α ^ 2 + b * α + c) / p)),
         by linarith! [hcol.symm]⟩

/-
PROBLEM
For distinct elements of `{0,...,p-1}` with `p` prime, and `p ∤ a`,
    `p` does not divide `a · (β-α)(γ-α)(γ-β)`.

PROVIDED SOLUTION
Since p is prime, p | a·(β-α)(γ-α)(γ-β) implies p divides one of the factors a, (β-α), (γ-α), (γ-β) (by Euclid's lemma applied iteratively). We know p ∤ a by hypothesis. For each difference: since α, β, γ are distinct elements of {0,...,p-1}, each difference has absolute value in {1,...,p-1}, so p cannot divide it (a nonzero integer with |x| < p is not divisible by p ≥ 2). Use Int.Prime.dvd_mul and show each factor is not divisible by p individually.
-/
theorem prime_not_dvd_a_product (p : ℕ) (hp : Nat.Prime p)
    (a : ℤ) (ha : ¬(p : ℤ) ∣ a)
    (α β γ : ℤ)
    (hα : 0 ≤ α) (hα' : α < (p : ℤ))
    (hβ : 0 ≤ β) (hβ' : β < (p : ℤ))
    (hγ : 0 ≤ γ) (hγ' : γ < (p : ℤ))
    (hαβ : α ≠ β) (hβγ : β ≠ γ) (hαγ : α ≠ γ) :
    ¬(p : ℤ) ∣ a * ((β - α) * (γ - α) * (γ - β)) := by
  haveI := Fact.mk hp; simp_all +decide [ ← ZMod.intCast_zmod_eq_zero_iff_dvd ] ;
  simp_all +decide [ sub_eq_iff_eq_add, ZMod.intCast_eq_intCast_iff' ];
  simp_all +decide [ Int.emod_eq_of_lt ];
  grind

/-! ## Main theorem: Generalized Quadratic Construction -/

/-- **Generalized Quadratic NTIL Theorem**: For any prime `p` and integers `a, b, c` with
    `p ∤ a`, the set `{(t, (at² + bt + c) mod p) : 0 ≤ t < p}` is a no-three-in-line set.

    This generalizes the parabolic construction (a=1, b=0, c=0) and shows that the family
    of valid algebraic NTIL constructions is much richer than previously formalized. -/
theorem generalQuadraticSet_no_three_in_line (a b c : ℤ) (p : ℕ) (hp : Nat.Prime p)
    (ha : ¬(p : ℤ) ∣ a) :
    NoThreeInLine' (generalQuadraticSet a b c p) := by
  intro pt_a ha' pt_b hb' pt_c hc' hab hbc hac hcol
  obtain ⟨ta, ta_range, rfl⟩ := Finset.mem_image.mp ha'
  obtain ⟨tb, tb_range, rfl⟩ := Finset.mem_image.mp hb'
  obtain ⟨tc, tc_range, rfl⟩ := Finset.mem_image.mp hc'
  have h_div : (p : ℤ) ∣ a * (((tb : ℤ) - ta) * ((tc : ℤ) - ta) * ((tc : ℤ) - tb)) :=
    collinear_generalQuadratic_dvd (↑ta) (↑tb) (↑tc) a b c (↑p) hcol
  exact absurd h_div (prime_not_dvd_a_product p hp a ha ta tb tc
    (by omega) (by exact_mod_cast Finset.mem_range.mp ta_range)
    (by omega) (by exact_mod_cast Finset.mem_range.mp tb_range)
    (by omega) (by exact_mod_cast Finset.mem_range.mp tc_range)
    (by intro h; apply hab; simp_all)
    (by intro h; apply hbc; simp_all)
    (by intro h; apply hac; simp_all))

/-! ## Balanced Structure Theorem -/

/-- Three points with the same second coordinate are collinear. -/
lemma same_snd_collinear (x₁ x₂ x₃ y : ℤ) :
    IntCollinear' (x₁, y) (x₂, y) (x₃, y) := by
  unfold IntCollinear'; ring

/-
PROBLEM
**Balanced Rows**: Any NTIL set of size 2n on {0,...,n-1}² has exactly 2 points per row.

PROVIDED SOLUTION
Each row (fixed first coordinate) has at most 2 points, since 3 points with the same first coordinate are collinear (by same_fst_collinear-like argument: IntCollinear' (r,y₁) (r,y₂) (r,y₃) simplifies to 0=0). The points' first coordinates lie in {0,...,n-1}, which has n elements. We need to show each fiber has exactly 2. Since the sum of fiber sizes equals |S| = 2n, and each of the at most n fibers has size ≤ 2, and the total is 2n, each of the n populated fibers must have exactly 2. Actually, the sum over all r in the image of fst of the fiber sizes equals S.card = 2n. The image has at most n elements, and each fiber has size ≤ 2, so sum ≤ 2·|image| ≤ 2n. Equality forces |image| = n and each fiber = 2. For r in {0,...,n-1} not in the image, the filter is empty (card 0 ≠ 2), but since the image has exactly n elements covering all of {0,...,n-1}, every r appears.
-/
theorem ntil_optimal_balanced_rows (n : ℕ) (_hn : 0 < n)
    (S : Finset (ℤ × ℤ))
    (hgrid : ∀ pt ∈ S, 0 ≤ pt.1 ∧ pt.1 < (n : ℤ) ∧ 0 ≤ pt.2 ∧ pt.2 < (n : ℤ))
    (hntl : NoThreeInLine' S)
    (hcard : S.card = 2 * n) :
    ∀ (r : ℤ), 0 ≤ r → r < (n : ℤ) →
      (S.filter (fun pt => pt.1 = r)).card = 2 := by
  intro r hr₀ hr₁
  have h_fibers_sum : ∑ r ∈ Finset.Ico 0 (n : ℤ), (S.filter (fun pt => pt.1 = r)).card = S.card := by
    rw [ ← Finset.card_eq_sum_card_fiberwise ];
    exact fun x hx => Finset.mem_coe.mpr ( Finset.mem_Ico.mpr ⟨ hgrid x hx |>.1, hgrid x hx |>.2.1 ⟩ );
  -- Each row (fixed first coordinate) has at most 2 points, since 3 points with the same first coordinate are collinear (by same_fst_collinear-like argument: IntCollinear' (r,y₁) (r,y₂) (r,y₃) simplifies to 0=0).
  have h_fiber_le_two : ∀ r : ℤ, 0 ≤ r → r < n → (S.filter (fun pt => pt.1 = r)).card ≤ 2 := by
    intros r hr₀ hr₁
    have h_fiber_le_two : ∀ t₁ t₂ t₃ : ℤ × ℤ, t₁ ∈ S → t₂ ∈ S → t₃ ∈ S → t₁.1 = r → t₂.1 = r → t₃.1 = r → t₁ ≠ t₂ → t₂ ≠ t₃ → t₁ ≠ t₃ → False := by
      intros t₁ t₂ t₃ ht₁ ht₂ ht₃ hr₁ hr₂ hr₃ h₁₂ h₂₃ h₁₃; specialize hntl t₁ ht₁ t₂ ht₂ t₃ ht₃; simp_all +decide [ IntCollinear' ] ;
    contrapose! h_fiber_le_two;
    obtain ⟨ t₁, ht₁, t₂, ht₂, t₃, ht₃, h ⟩ := Finset.two_lt_card.mp h_fiber_le_two; use t₁, t₂, t₃; aesop;
  contrapose! h_fibers_sum;
  exact ne_of_lt ( lt_of_lt_of_le ( Finset.sum_lt_sum ( fun x hx => h_fiber_le_two x ( Finset.mem_Ico.mp hx |>.1 ) ( Finset.mem_Ico.mp hx |>.2 ) ) ⟨ r, Finset.mem_Ico.mpr ⟨ hr₀, hr₁ ⟩, lt_of_le_of_ne ( h_fiber_le_two r hr₀ hr₁ ) h_fibers_sum ⟩ ) ( by norm_num; linarith ) )

/-
PROBLEM
**Balanced Columns**: Any NTIL set of size 2n on {0,...,n-1}² has exactly 2 points per column.

PROVIDED SOLUTION
Same argument as ntil_optimal_balanced_rows but using the second coordinate. Three points with the same second coordinate are collinear (same_snd_collinear is already proved). Project onto the second coordinate: each fiber (column) has ≤ 2 points. Since S.card = 2n and there are at most n possible second coordinates, equality forces each column to have exactly 2 points.
-/
theorem ntil_optimal_balanced_cols (n : ℕ) (_hn : 0 < n)
    (S : Finset (ℤ × ℤ))
    (hgrid : ∀ pt ∈ S, 0 ≤ pt.1 ∧ pt.1 < (n : ℤ) ∧ 0 ≤ pt.2 ∧ pt.2 < (n : ℤ))
    (hntl : NoThreeInLine' S)
    (hcard : S.card = 2 * n) :
    ∀ (c : ℤ), 0 ≤ c → c < (n : ℤ) →
      (S.filter (fun pt => pt.2 = c)).card = 2 := by
  intros c hc hc';
  -- Let's count the number of points in each column.
  have h_col_count : ∑ c ∈ Finset.Ico 0 (n : ℤ), (S.filter (fun pt => pt.2 = c)).card = 2 * n := by
    rw [ ← hcard, ← Finset.card_eq_sum_card_fiberwise ];
    exact fun x hx => Finset.mem_Ico.mpr ⟨ hgrid x hx |>.2.2.1, hgrid x hx |>.2.2.2 ⟩;
  -- Since each column has at most 2 points, and the total number of points is 2n, each column must have exactly 2 points.
  have h_col_card_le_two : ∀ c ∈ Finset.Ico 0 (n : ℤ), (S.filter (fun pt => pt.2 = c)).card ≤ 2 := by
    intros c hc
    have h_col_card_le_two : ∀ pt₁ pt₂ pt₃ : ℤ × ℤ, pt₁ ∈ S → pt₂ ∈ S → pt₃ ∈ S → pt₁.2 = c → pt₂.2 = c → pt₃.2 = c → pt₁ ≠ pt₂ → pt₂ ≠ pt₃ → pt₁ ≠ pt₃ → False := by
      intros pt₁ pt₂ pt₃ hpt₁ hpt₂ hpt₃ hc₁ hc₂ hc₃ hne₁₂ hne₂₃ hne₁₃; specialize hntl pt₁ hpt₁ pt₂ hpt₂ pt₃ hpt₃; simp_all +decide [ IntCollinear' ] ;
    contrapose! h_col_card_le_two;
    obtain ⟨ s, hs ⟩ := Finset.two_lt_card.mp h_col_card_le_two;
    rcases hs with ⟨ hs₁, t, ht₁, u, hu₁, hst, hsu, htu ⟩ ; use s, t, u ; aesop;
  contrapose! h_col_count;
  exact ne_of_lt ( lt_of_lt_of_le ( Finset.sum_lt_sum ( fun x hx => h_col_card_le_two x hx ) ⟨ c, Finset.mem_Ico.mpr ⟨ hc, hc' ⟩, lt_of_le_of_ne ( h_col_card_le_two c ( Finset.mem_Ico.mpr ⟨ hc, hc' ⟩ ) ) h_col_count ⟩ ) ( by norm_num; linarith ) )

/-! ## Quadratic Root Bound -/

/-
PROBLEM
**Quadratic Root Bound**: A quadratic congruence `ax² + bx + c ≡ 0 (mod p)` with
    `p` prime and `p ∤ a` has at most 2 solutions in `{0,...,p-1}`.

    This is proved elementarily without polynomial ring theory: if three roots existed,
    pairwise difference arguments yield `p | a(s₂ - s₃)`, contradicting distinctness.

PROVIDED SOLUTION
Assume for contradiction that s₁, s₂, s₃ are three distinct solutions of ax² + bx + c ≡ 0 mod p. From p | (as₁² + bs₁ + c) and p | (as₂² + bs₂ + c), subtract to get p | a(s₁²-s₂²) + b(s₁-s₂) = (s₁-s₂)(a(s₁+s₂)+b). Since p is prime and p ∤ (s₁-s₂) (because 0 < |s₁-s₂| < p), we get p | (a(s₁+s₂)+b). Similarly from s₁ and s₃: p | (a(s₁+s₃)+b). Subtracting: p | a(s₂-s₃). Since p ∤ a (hypothesis) and p is prime, p | (s₂-s₃). But 0 < |s₂-s₃| < p, contradiction.
-/
theorem quadratic_roots_le_two (p : ℕ) (hp : Nat.Prime p)
    (a b c : ℤ) (ha : ¬(p : ℤ) ∣ a) :
    ∀ (s₁ s₂ s₃ : ℤ),
      0 ≤ s₁ → s₁ < p → 0 ≤ s₂ → s₂ < p → 0 ≤ s₃ → s₃ < p →
      s₁ ≠ s₂ → s₂ ≠ s₃ → s₁ ≠ s₃ →
      (p : ℤ) ∣ (a * s₁ ^ 2 + b * s₁ + c) →
      (p : ℤ) ∣ (a * s₂ ^ 2 + b * s₂ + c) →
      ¬(p : ℤ) ∣ (a * s₃ ^ 2 + b * s₃ + c) := by
  intro s₁ s₂ s₃ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁;
  intro h₁₂;
  -- Subtracting the equations $p \mid a(s₁^2-s₂^2) + b(s₁-s₂)$ and $p \mid a(s₁^2-s₃^2) + b(s₁-s₃)$, we get $p \mid a(s₂-s₃)$.
  have h_diff : (p : ℤ) ∣ a * (s₂ - s₃) := by
    have h_diff : (p : ℤ) ∣ (s₁ - s₂) * (a * (s₁ + s₂) + b) ∧ (p : ℤ) ∣ (s₁ - s₃) * (a * (s₁ + s₃) + b) := by
      exact ⟨ by convert dvd_sub h₁₀ h₁₁ using 1; ring, by convert dvd_sub h₁₀ h₁₂ using 1; ring ⟩;
    -- Since $p$ is prime and does not divide $a$, it must divide one of the factors in each product.
    have h_div_factor : (p : ℤ) ∣ a * (s₁ + s₂) + b ∧ (p : ℤ) ∣ a * (s₁ + s₃) + b := by
      exact ⟨ Or.resolve_left ( Int.Prime.dvd_mul' hp h_diff.1 ) ( by intro h; exact h₇ <| by obtain ⟨ k, hk ⟩ := h; nlinarith [ show k = 0 by nlinarith ] ), Or.resolve_left ( Int.Prime.dvd_mul' hp h_diff.2 ) ( by intro h; exact h₉ <| by obtain ⟨ k, hk ⟩ := h; nlinarith [ show k = 0 by nlinarith ] ) ⟩;
    convert dvd_sub h_div_factor.1 h_div_factor.2 using 1 ; ring;
  exact absurd ( Int.Prime.dvd_mul' hp h_diff ) ( by exact not_or.mpr ⟨ ha, by intro h; exact h₈ <| by obtain ⟨ k, hk ⟩ := h; nlinarith [ show k = 0 by nlinarith ] ⟩ )

/-! ## Bounded Intersection Theorem -/

/-
PROBLEM
**Bounded Intersection Theorem**: Two distinct generalized quadratic NTIL sets
    (differing in their coefficients mod `p`) share at most 2 points.

    More precisely: if the polynomials `a₁t² + b₁t + c₁` and `a₂t² + b₂t + c₂` differ
    mod `p` and both have `p ∤ aᵢ`, then there are at most 2 values of `t ∈ {0,...,p-1}`
    at which the two polynomials agree mod `p`.

PROVIDED SOLUTION
This reduces to the quadratic root bound. Note that a₁*t² + b₁*t + c₁ - (a₂*t² + b₂*t + c₂) = (a₁-a₂)*t² + (b₁-b₂)*t + (c₁-c₂).

Case 1: If p ∤ (a₁-a₂), apply quadratic_roots_le_two directly with a := (a₁-a₂), b := (b₁-b₂), c := (c₁-c₂). The hypothesis ha : ¬(p : ℤ) ∣ (a₁-a₂) gives us the non-degeneracy condition. Convert the expressions using `ring` since (a₁-a₂)*t² + (b₁-b₂)*t + (c₁-c₂) = a₁*t² + b₁*t + c₁ - (a₂*t² + b₂*t + c₂).

Case 2: If p | (a₁-a₂), then by hdiff, either p ∤ (b₁-b₂) or p ∤ (c₁-c₂). If p | (a₁-a₂) and both p | h₁ and p | h₂ (the divisibility for t₁ and t₂), then p | ((b₁-b₂)(t₁-t₂)). Since p is prime and p ∤ (b₁-b₂) (if that's the case), we get p | (t₁-t₂), but 0 < |t₁-t₂| < p, contradiction. If p | (b₁-b₂) too, then p ∤ (c₁-c₂) (by hdiff), so the difference polynomial is just (c₁-c₂) mod p ≠ 0, which means NO t works, contradicting that t₁ is a root.
-/
set_option maxHeartbeats 400000 in
theorem quadratic_ntil_intersection_le_two (p : ℕ) (hp : Nat.Prime p)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ)
    (ha₁ : ¬(p : ℤ) ∣ a₁) (ha₂ : ¬(p : ℤ) ∣ a₂)
    (hdiff : ¬((p : ℤ) ∣ (a₁ - a₂) ∧ (p : ℤ) ∣ (b₁ - b₂) ∧ (p : ℤ) ∣ (c₁ - c₂))) :
    ∀ (t₁ t₂ t₃ : ℤ),
      0 ≤ t₁ → t₁ < p → 0 ≤ t₂ → t₂ < p → 0 ≤ t₃ → t₃ < p →
      t₁ ≠ t₂ → t₂ ≠ t₃ → t₁ ≠ t₃ →
      (p : ℤ) ∣ (a₁ * t₁ ^ 2 + b₁ * t₁ + c₁ - (a₂ * t₁ ^ 2 + b₂ * t₁ + c₂)) →
      (p : ℤ) ∣ (a₁ * t₂ ^ 2 + b₁ * t₂ + c₁ - (a₂ * t₂ ^ 2 + b₂ * t₂ + c₂)) →
      ¬(p : ℤ) ∣ (a₁ * t₃ ^ 2 + b₁ * t₃ + c₁ - (a₂ * t₃ ^ 2 + b₂ * t₃ + c₂)) := by
  -- This reduces to the quadratic root bound applied to the difference polynomial
  -- (a₁-a₂)t² + (b₁-b₂)t + (c₁-c₂)
  intro t₁ t₂ t₃ ht₁ ht₁' ht₂ ht₂' ht₃ ht₃' h₁₂ h₂₃ h₁₃ h₁ h₂ h₃
  by_cases h : (p : ℤ) ∣ (a₁ - a₂);
  · haveI := Fact.mk hp; simp_all ( config := { decide := Bool.true } ) [ ← ZMod.intCast_zmod_eq_zero_iff_dvd, sub_eq_iff_eq_add ] ;
    -- Since $t₁$, $t₂$, and $t₃$ are distinct and satisfy the same linear equation modulo $p$, we can subtract the equations to get $(b₁ - b₂)(t₂ - t₁) ≡ 0 \pmod{p}$ and $(b₁ - b₂)(t₃ - t₁) ≡ 0 \pmod{p}$.
    have h_diffs : (b₁ - b₂ : ZMod p) * (t₂ - t₁) = 0 ∧ (b₁ - b₂ : ZMod p) * (t₃ - t₁) = 0 := by
      exact ⟨ by linear_combination' h₂ - h₁, by linear_combination' h₃ - h₁ ⟩;
    by_cases h : ( b₁ - b₂ : ZMod p ) = 0 <;> simp_all +decide [ sub_eq_iff_eq_add ];
    simp_all +decide [ ZMod.intCast_eq_intCast_iff' ];
    exact h₁₂ ( by linarith [ Int.emod_eq_of_lt ht₁ ht₁', Int.emod_eq_of_lt ht₂ ht₂' ] );
  · -- Applying the quadratic_roots_le_two theorem with a = a₁ - a₂, b = b₁ - b₂, and c = c₁ - c₂.
    have := quadratic_roots_le_two p hp (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) h; simp_all +decide [ sub_eq_iff_eq_add ] ;
    exact this t₁ t₂ t₃ ht₁ ht₁' ht₂ ht₂' ht₃ ht₃' h₁₂ h₂₃ h₁₃ ( by convert h₁ using 1; ring ) ( by convert h₂ using 1; ring ) ( by convert h₃ using 1; ring )

/-! ## Combined results -/

/-- **Family theorem**: For any prime `p`, the generalized quadratic construction produces
    a rich family of NTIL sets, each of size `p`, with pairwise intersection at most 2. -/
theorem ntil_family_for_prime (p : ℕ) (hp : Nat.Prime p)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℤ) (ha₁ : ¬(p : ℤ) ∣ a₁) (ha₂ : ¬(p : ℤ) ∣ a₂)
    (hdiff : ¬((p : ℤ) ∣ (a₁ - a₂) ∧ (p : ℤ) ∣ (b₁ - b₂) ∧ (p : ℤ) ∣ (c₁ - c₂))) :
    NoThreeInLine' (generalQuadraticSet a₁ b₁ c₁ p) ∧
    NoThreeInLine' (generalQuadraticSet a₂ b₂ c₂ p) ∧
    (generalQuadraticSet a₁ b₁ c₁ p).card = p ∧
    (generalQuadraticSet a₂ b₂ c₂ p).card = p ∧
    (∀ t₁ t₂ t₃ : ℤ,
      0 ≤ t₁ → t₁ < p → 0 ≤ t₂ → t₂ < p → 0 ≤ t₃ → t₃ < p →
      t₁ ≠ t₂ → t₂ ≠ t₃ → t₁ ≠ t₃ →
      (p : ℤ) ∣ (a₁ * t₁ ^ 2 + b₁ * t₁ + c₁ - (a₂ * t₁ ^ 2 + b₂ * t₁ + c₂)) →
      (p : ℤ) ∣ (a₁ * t₂ ^ 2 + b₁ * t₂ + c₁ - (a₂ * t₂ ^ 2 + b₂ * t₂ + c₂)) →
      ¬(p : ℤ) ∣ (a₁ * t₃ ^ 2 + b₁ * t₃ + c₁ - (a₂ * t₃ ^ 2 + b₂ * t₃ + c₂))) := by
  exact ⟨generalQuadraticSet_no_three_in_line a₁ b₁ c₁ p hp ha₁,
         generalQuadraticSet_no_three_in_line a₂ b₂ c₂ p hp ha₂,
         generalQuadraticSet_card a₁ b₁ c₁ p,
         generalQuadraticSet_card a₂ b₂ c₂ p,
         quadratic_ntil_intersection_le_two p hp a₁ b₁ c₁ a₂ b₂ c₂ ha₁ ha₂ hdiff⟩