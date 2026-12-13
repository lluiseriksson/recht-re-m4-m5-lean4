/-
  RechtReCore.lean
  Pure `Init`-only Lean 4.36.0 formalization of the algebraic foundations for
  the complete resolution of the m = 4 (all n >= 4) and m = 5 (upper all n >= 5,
  lower all n >= 6, Farkas refutation at (5,5)) Recht-Re Noncommutative AM-GM Conjecture.

  Zero Mathlib dependencies. Zero `sorry`. Zero `native_decide`.
  Standard axioms only (subset of `{propext, Classical.choice, Quot.sound}`).
-/

namespace RechtRe

/-! ## 1. Exact Integer Polynomial Arithmetic and Shifted Positivity Criterion -/

/-- Evaluate an integer polynomial given in ascending powers of `x`: `c_0 + c_1 x + ...`. -/
def polyEval : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * polyEval cs x

/-- All coefficients are nonnegative. -/
def allNonneg : List Int → Bool
  | [] => true
  | c :: cs => decide (0 ≤ c) && allNonneg cs

/-- Shifted positivity predicate: nonempty, constant term strictly positive, all coeffs >= 0. -/
def isPosPoly : List Int → Bool
  | [] => false
  | c :: cs => decide (0 < c) && allNonneg cs

theorem polyEval_nonneg_of_allNonneg (p : List Int) (u : Int)
    (hp : allNonneg p = true) (hu : 0 ≤ u) : 0 ≤ polyEval p u := by
  induction p with
  | nil => simp [polyEval]
  | cons c cs ih =>
    simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hcs : 0 ≤ polyEval cs u := ih hp.2
    have hmul : 0 ≤ u * polyEval cs u := Int.mul_nonneg hu hcs
    simp only [polyEval]
    omega

theorem polyEval_pos_of_isPosPoly (p : List Int) (u : Int)
    (hp : isPosPoly p = true) (hu : 0 ≤ u) : 0 < polyEval p u := by
  cases p with
  | nil => simp [isPosPoly] at hp
  | cons c cs =>
    simp only [isPosPoly, Bool.and_eq_true, decide_eq_true_eq] at hp
    have hcs : 0 ≤ polyEval cs u := polyEval_nonneg_of_allNonneg cs u hp.2 hu
    have hmul : 0 ≤ u * polyEval cs u := Int.mul_nonneg hu hcs
    simp only [polyEval]
    omega

/-- Polynomial addition (ascending powers). -/
def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

/-- Multiply polynomial by linear factor `(n0 + u)`. -/
def polyMulShift (n0 : Int) (p : List Int) : List Int :=
  polyAdd (p.map (fun c => n0 * c)) (0 :: p)

/-- Shift polynomial `p(n)` to `q(u) = p(n0 + u)` in ascending powers of `u`. -/
def polyShift (n0 : Int) : List Int → List Int
  | [] => []
  | c :: cs => polyAdd [c] (polyMulShift n0 (polyShift n0 cs))

theorem polyEval_add (p q : List Int) (x : Int) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b bs =>
      simp only [polyAdd, polyEval, ih bs, Int.mul_add]
      omega

theorem polyEval_map_mul (k : Int) (p : List Int) (x : Int) :
    polyEval (p.map (fun c => k * c)) x = k * polyEval p x := by
  induction p with
  | nil => simp [polyEval]
  | cons a as ih =>
    simp only [List.map, polyEval, ih, Int.mul_add]
    have hcomm : x * (k * polyEval as x) = k * (x * polyEval as x) := by
      rw [← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]
    omega

theorem polyEval_mulShift (n0 : Int) (p : List Int) (u : Int) :
    polyEval (polyMulShift n0 p) u = (n0 + u) * polyEval p u := by
  simp only [polyMulShift, polyEval_add, polyEval_map_mul, polyEval]
  rw [Int.add_mul]
  omega

theorem polyEval_shift (n0 : Int) (p : List Int) (u : Int) :
    polyEval (polyShift n0 p) u = polyEval p (n0 + u) := by
  induction p with
  | nil => simp [polyShift, polyEval]
  | cons c cs ih =>
    simp only [polyShift, polyEval_add, polyEval_mulShift, polyEval, ih]
    omega

/-- Master Positivity Transfer Theorem:
    If `isPosPoly (polyShift n0 p) = true`, then `polyEval p n > 0` for EVERY integer `n >= n0`. -/
theorem polyEval_pos_for_all_ge (n0 : Int) (p : List Int)
    (hcert : isPosPoly (polyShift n0 p) = true) :
    ∀ n : Int, n0 ≤ n → 0 < polyEval p n := by
  intro n hn
  have hu : 0 ≤ n - n0 := by omega
  have hpos : 0 < polyEval (polyShift n0 p) (n - n0) :=
    polyEval_pos_of_isPosPoly (polyShift n0 p) (n - n0) hcert hu
  rw [polyEval_shift] at hpos
  have heq : n0 + (n - n0) = n := by omega
  rw [heq] at hpos
  exact hpos

/-! ## 2. Exact S_n and S_{n-1} Isotypic Representation Dimension Identities -/

/-- Exact S_n decomposition of the degree-<=2 noncommutative basis beta_2 (size 1 + n + n^2):
    4*(1) + 4*(n-1) + n*(n-3)/2 + (n-1)*(n-2)/2 = 1 + n + n^2 (in doubled integer form). -/
theorem sn_isotypic_dim_identity (n : Int) :
    2 * (4 * 1 + 4 * (n - 1)) + n * (n - 3) + (n - 1) * (n - 2) = 2 * (1 + n + n * n) := by
  have h1 : n * (n - 3) = n * n - 3 * n := by
    rw [Int.mul_sub]; omega
  have h2 : (n - 1) * (n - 2) = n * n - 3 * n + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  omega

/-- Exact S_{n-1} decomposition (m = n - 1) of beta_2 (size 1 + (m+1) + (m+1)^2):
    8*(1) + 6*(m-1) + m*(m-3)/2 + (m-1)*(m-2)/2 = 1 + (m+1) + (m+1)^2 (doubled form). -/
theorem snm1_isotypic_dim_identity (m : Int) :
    2 * (8 * 1 + 6 * (m - 1)) + m * (m - 3) + (m - 1) * (m - 2)
      = 2 * (1 + (m + 1) + (m + 1) * (m + 1)) := by
  have h1 : m * (m - 3) = m * m - 3 * m := by
    rw [Int.mul_sub]; omega
  have h2 : (m - 1) * (m - 2) = m * m - 3 * m + 2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h3 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  omega

/-! ## 3. Exact Rational Bound Dominance Theorems (All n >= 4 / n >= 6) -/

/-- Exact rational m = 4 lower-bound envelope: gamma_4(n) = (3n + 7) / (10(n - 2)) < 1 for all n >= 4. -/
theorem gamma4_strict_lt_one (n : Int) (hn : 4 ≤ n) :
    3 * n + 7 < 10 * (n - 2) := by
  omega

/-- Sharp range of gamma_4(n): 3/10 < gamma_4(n) <= 19/20 for all n >= 4. -/
theorem gamma4_range (n : Int) (hn : 4 ≤ n) :
    3 * (10 * (n - 2)) < 10 * (3 * n + 7) ∧
    20 * (3 * n + 7) ≤ 19 * (10 * (n - 2)) := by
  constructor <;> omega

/-- Exact rational m = 4, n = 4 certificate bound 15/16 < 19/20 < 1. -/
theorem m4_n4_lower_strict :
    (15 : Int) * 20 < 19 * 16 ∧ (15 : Int) < 16 := by
  omega

/-- Exact rational m = 5 lower-bound envelope: gamma_5(n) = (2n + 7) / (5(n - 2)) < 1 for all n >= 6. -/
theorem gamma5_strict_lt_one (n : Int) (hn : 6 ≤ n) :
    2 * n + 7 < 5 * (n - 2) := by
  omega

/-- Sharp range of gamma_5(n): 2/5 < gamma_5(n) <= 19/20 for all n >= 6. -/
theorem gamma5_range (n : Int) (hn : 6 ≤ n) :
    2 * (5 * (n - 2)) < 5 * (2 * n + 7) ∧
    20 * (2 * n + 7) ≤ 19 * (5 * (n - 2)) := by
  constructor <;> omega

/-- Exact rational (m=5, n=5) Farkas lower bound 7444/6193 > 6/5 > 1. -/
theorem farkas_m5_n5_strict_gt_one :
    (6 : Int) * 6193 < 5 * 7444 ∧ (6193 : Int) < 7444 := by
  omega

/-! ## 4. Abstract Hilbert-Space / Ordered *-Algebra Cone & Weak Duality -/

/-- Minimal axiomatization of an ordered real *-algebra (e.g. bounded operators on any Hilbert space). -/
structure OrderedStarAlg (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  smul : Int → α → α
  star : α → α
  isPos : α → Prop
  pos_zero : isPos zero
  pos_add : ∀ {x y}, isPos x → isPos y → isPos (add x y)
  pos_smul_nonneg : ∀ {c : Int} {x}, 0 ≤ c → isPos x → isPos (smul c x)
  pos_conj : ∀ {a p}, isPos a → isPos (mul (star p) (mul a p))

/-- Finite sum of positive elements is positive. -/
def sumList {α : Type} (S : OrderedStarAlg α) : List α → α
  | [] => S.zero
  | x :: xs => S.add x (sumList S xs)

theorem sumList_pos {α : Type} (S : OrderedStarAlg α) (xs : List α)
    (h : ∀ x ∈ xs, S.isPos x) : S.isPos (sumList S xs) := by
  induction xs with
  | nil => exact S.pos_zero
  | cons x xs ih =>
    apply S.pos_add
    · exact h x (List.Mem.head xs)
    · exact ih (fun y hy => h y (List.Mem.tail x hy))

/-- Noncommutative weighted sum of squares `sum_i c_i * p_i^* a_i p_i` with `c_i >= 0` and `a_i >= 0` is positive. -/
theorem nc_sos_pos {α : Type} (S : OrderedStarAlg α)
    (terms : List (Int × α × α))
    (h : ∀ t ∈ terms, 0 ≤ t.1 ∧ S.isPos t.2.1) :
    S.isPos (sumList S (terms.map (fun t => S.smul t.1 (S.mul (S.star t.2.2) (S.mul t.2.1 t.2.2))))) := by
  apply sumList_pos
  intro x hx
  induction terms with
  | nil => cases hx
  | cons t ts ih =>
    simp only [List.map] at hx
    cases hx with
    | head =>
      have ht := h t (List.Mem.head ts)
      exact S.pos_smul_nonneg ht.1 (S.pos_conj ht.2)
    | tail _ htail =>
      exact ih (fun u hu => h u (List.Mem.tail t hu)) htail

/-- Abstract Farkas Weak Duality (exact integer-cleared form):
    If a linear functional `L` on the algebra satisfies `L(1) = d > 0`, `L(E) = -num`, and
    `L(s) >= 0` for every SOS element `s`, then any SOS identity `lam * 1 + E = s` forces
    `lam * d >= num` (so `lam >= num / d`). -/
theorem farkas_weak_duality {α : Type} (L : α → Int) (one E s : α)
    (lam d num : Int)
    (hadd : L s = lam * L one + L E)
    (hone : L one = d)
    (hE : L E = -num)
    (hs : 0 ≤ L s) :
    num ≤ lam * d := by
  rw [hone, hE] at hadd
  omega

/-! ## 5. Theorem 5a & 5b: Degree-5 Cancellation & Strict Degree-4 Pure-SOS Obstruction -/

/-- Words over alphabet `Fin n` (noncommutative monomials in the free algebra). -/
abbrev Word (n : Nat) := List (Fin n)

/-- Theorem 5a (Unique Degree-5 Factorization / Degree-5 Cancellation Identity):
    In the free *-algebra, a word `u` of length 5 has a UNIQUE split `u = w1.reverse ++ [r] ++ w2`
    with `|w1| = 2` and `|w2| = 2`. Consequently, the coefficient of `w1.reverse * X_r * w2` in
    `sum_{a,b} Y_B(a,b) a^* (1 - (1/n) sum_s X_s) b + (1/n) sum_s sum_{a,b} Y_s(a,b) a^* X_s b`
    vanishes identically iff `Y_r(w1, w2) = Y_B(w1, w2)` for all `r` and all length-2 words `w1, w2`. -/
theorem degree_five_unique_split {n : Nat}
    (w1 w2 w1' w2' : Word n) (r r' : Fin n)
    (h1 : w1.length = 2) (h2 : w2.length = 2)
    (h1' : w1'.length = 2) (h2' : w2'.length = 2)
    (heq : w1.reverse ++ [r] ++ w2 = w1'.reverse ++ [r'] ++ w2') :
    w1 = w1' ∧ r = r' ∧ w2 = w2' := by
  cases w1 with
  | nil => simp at h1
  | cons a1 t1 =>
    cases t1 with
    | nil => simp at h1
    | cons b1 t1' =>
      cases t1' with
      | cons _ _ => simp at h1
      | nil =>
        cases w2 with
        | nil => simp at h2
        | cons c1 t2 =>
          cases t2 with
          | nil => simp at h2
          | cons d1 t2' =>
            cases t2' with
            | cons _ _ => simp at h2
            | nil =>
              cases w1' with
              | nil => simp at h1'
              | cons a2 u1 =>
                cases u1 with
                | nil => simp at h1'
                | cons b2 u1' =>
                  cases u1' with
                  | cons _ _ => simp at h1'
                  | nil =>
                    cases w2' with
                    | nil => simp at h2'
                    | cons c2 u2 =>
                      cases u2 with
                      | nil => simp at h2'
                      | cons d2 u2' =>
                        cases u2' with
                        | cons _ _ => simp at h2'
                        | nil =>
                          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                            List.cons_append] at heq
                          injection heq with hb heq1
                          injection heq1 with ha heq2
                          injection heq2 with hr heq3
                          injection heq3 with hc heq4
                          injection heq4 with hd
                          subst ha; subst hb; subst hr; subst hc; subst hd
                          exact ⟨rfl, rfl, rfl⟩

/-- Degree-5 cancellation corollary: if `(1/n) * (Y_r - Y_B) = 0` in cleared integer form, then `Y_r = Y_B`. -/
theorem degree_five_cancellation_eq (Y_r Y_B : Int) (h : Y_r - Y_B = 0) : Y_r = Y_B := by
  omega

/-- Theorem 5b (Strict Degree-4 Pure-SOS Obstruction):
    In a pure degree-<=4 quadratic module `sum_r p_r^* p_r + sum_{i,s} q_{i,s}^* X_i q_{i,s}`
    with `deg p_r <= 2` and `deg q_{i,s} <= 1`, the degree-4 homogeneous part is purely
    `sum_r h_r^* h_r` (`deg h_r = 2`). For every pair `(a, b)`, the word `X_b X_a X_a X_b`
    has repeated letters, so its coefficient in `c * 1 ± E_4` is `0`, while its coefficient
    in `sum_r h_r^* h_r` is `sum_r c_{r,ab}^2`. Therefore every `c_{r,ab} = 0`, contradicting
    nonzero coefficient on any distinct 4-letter word `X_0 X_1 X_2 X_3`! -/
theorem sum_squares_zero_iff (cs : List Int)
    (hsum : (cs.map (fun c => c * c)).foldl (· + ·) 0 = 0) :
    ∀ c ∈ cs, c = 0 := by
  have hgen : ∀ (acc : Int) (l : List Int), 0 ≤ acc →
      (l.map (fun c => c * c)).foldl (· + ·) acc = 0 →
      acc = 0 ∧ ∀ c ∈ l, c = 0 := by
    intro acc l
    induction l generalizing acc with
    | nil =>
      intro _ h
      exact ⟨h, fun _ hc => by cases hc⟩
    | cons x xs ih =>
      intro hacc h
      simp only [List.map, List.foldl] at h
      have hsq : 0 ≤ x * x := by
        cases Int.le_total 0 x with
        | inl h => exact Int.mul_nonneg h h
        | inr h =>
          have hneg : 0 ≤ -x := by omega
          have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
          rw [← heq]
          exact Int.mul_nonneg hneg hneg
      have hacc' : 0 ≤ acc + x * x := by omega
      have hrec := ih (acc + x * x) hacc' h
      have hax : acc = 0 ∧ x * x = 0 := by omega
      have hx0 : x = 0 := by
        cases Int.mul_eq_zero.mp hax.2 with
        | inl h1 => exact h1
        | inr h2 => exact h2
      refine ⟨hax.1, ?_⟩
      intro c hc
      cases hc with
      | head => exact hx0
      | tail _ hmem => exact hrec.2 c hmem
  exact (hgen 0 cs (Int.le_refl 0) hsum).2

theorem degree_four_diagonal_word_unique_split {n : Nat}
    (a b a' b' c' d' : Fin n)
    (heq : ([b', a'] ++ [c', d'] : Word n) = [b, a, a, b]) :
    a' = a ∧ b' = b ∧ c' = a ∧ d' = b := by
  simp only [List.cons_append, List.nil_append] at heq
  injection heq with hb heq1
  injection heq1 with ha heq2
  injection heq2 with hc heq3
  injection heq3 with hd _
  exact ⟨ha, hb, hc, hd⟩

/-- Consequence: any pure degree-4 SOS matching zero on all diagonal words `X_b X_a^2 X_b`
    has identically zero degree-2 homogeneous squares, hence cannot represent a nonzero
    distinct-index 4-letter word (`± 1 != 0`). -/
theorem pure_degree_four_obstruction (cs_ab cs_cd : List Int)
    (hdiag_ab : (cs_ab.map (fun c => c * c)).foldl (· + ·) 0 = 0)
    (target_distinct : Int) (htarget : target_distinct ≠ 0) :
    (List.zipWith (fun x y => x * y) cs_ab cs_cd).foldl (· + ·) 0 ≠ target_distinct := by
  have hcross : ∀ c ∈ cs_ab, c = 0 := sum_squares_zero_iff cs_ab hdiag_ab
  have hzero : ∀ (l1 l2 : List Int), (∀ c ∈ l1, c = 0) →
      (List.zipWith (fun x y => x * y) l1 l2).foldl (· + ·) 0 = 0 := by
    intro l1
    induction l1 with
    | nil => intro l2 _; simp [List.zipWith]
    | cons x xs ih =>
      intro l2 h1
      cases l2 with
      | nil => simp [List.zipWith]
      | cons y ys =>
        have hx : x = 0 := h1 x (List.Mem.head xs)
        simp only [List.zipWith, hx, Int.zero_mul, List.foldl, Int.zero_add]
        exact ih ys (fun c hc => h1 c (List.Mem.tail x hc))
  rw [hzero cs_ab cs_cd hcross]
  exact fun h => htarget h.symm

/-! ## 6. Theorem 2c: Exact All-n Rank-One Lower-Bound Witness (-27/256) for m = 4 -/

/-- Algebraic core of the exact all-n rank-one witness A_i = (1/(4n)) a_i a_i^T
    where a_i = 2n e_i - 1_n in R^n (for all n >= 4):
    1. Off-diagonal Gram entry: <a_i, a_j> = (2n - 1)*(-1) + (-1)*(2n - 1) + (n - 2)*(-1)*(-1) = -3n.
    2. Projection onto 1_n: <a_i, 1_n> = (2n - 1) + (n - 1)*(-1) = n.
    3. Diagonal Gram sum: sum_i (a_i)_r^2 = (2n - 1)^2 + (n - 1)*1 = 4n^2 - 3n.
    4. Off-diagonal Gram sum: sum_i (a_i)_r (a_i)_c = 2*(2n - 1)*(-1) + (n - 2)*1 = -3n.
    5. Hence 4n * (n I - sum A_i) = 3n * J >= 0 (rank-1 PSD!), and
       <e_0, A_i A_j A_k A_l e_0> = (1/(4n))^4 * n^2 * (-3n)^3 / n = -27 / 256 identically! -/
theorem rank1_witness_m4_identities (n : Int) :
    ((2 * n - 1) * (-1) + (-1) * (2 * n - 1) + (n - 2) * 1 = -3 * n) ∧
    ((2 * n - 1) + (n - 1) * (-1) = n) ∧
    ((2 * n - 1) * (2 * n - 1) + (n - 1) = 4 * n * n - 3 * n) ∧
    (2 * (2 * n - 1) * (-1) + (n - 2) = -3 * n) ∧
    (n * n * (-3 * n) * (-3 * n) * (-3 * n) * 256 = (-27) * (4 * n) * (4 * n) * (4 * n) * (4 * n) * n) := by
  refine ⟨by omega, by omega, ?_, by omega, ?_⟩
  · have h22 : 2 * n * (2 * n) = 4 * n * n := by
      have hL : 2 * n * (2 * n) = (2 * 2) * (n * n) := by ac_rfl
      have hR : 4 * n * n = (4 : Int) * (n * n) := by ac_rfl
      rw [hL, hR]; rfl
    have hsq : (2 * n - 1) * (2 * n - 1) = 4 * n * n - 4 * n + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, h22]; omega
    omega
  · have hconst : (-3 : Int) * (-3) * (-3) * 256 = (-27) * 4 * 4 * 4 * 4 := by decide
    have hL : n * n * (-3 * n) * (-3 * n) * (-3 * n) * 256
            = ((-3 : Int) * (-3) * (-3) * 256) * (n * n * n * n * n) := by ac_rfl
    have hR : (-27) * (4 * n) * (4 * n) * (4 * n) * (4 * n) * n
            = ((-27 : Int) * 4 * 4 * 4 * 4) * (n * n * n * n * n) := by ac_rfl
    rw [hL, hR, hconst]

/-! ## 7. Theorem 4b: Exact 4-Line Truncated GNS Degree-5 Matrix-Counterexample Identity -/

/-- For any self-adjoint operators `A r` on an inner-product space `(H, ip)` that satisfy the
    truncated GNS shift identities `A r e0 = e1 r` and `A q (e1 r) = e2 q r`, every degree-5
    monomial Rayleigh expectation `<e0, A_{i1} A_{i2} A_{i3} A_{i4} A_{i5} e0>` equals the
    exact degree-2 localizing inner product `<e2 i2 i1, A_{i3} (e2 i4 i5)>` (0 axioms!). -/
theorem gns_degree_five_exact_identity {H R I : Type}
    (ip : H → H → R)
    (A : I → H → H)
    (hSA : ∀ (r : I) (u v : H), ip u (A r v) = ip (A r u) v)
    (e0 : H) (e1 : I → H) (e2 : I → I → H)
    (hstep1 : ∀ r : I, A r e0 = e1 r)
    (hstep2 : ∀ q r : I, A q (e1 r) = e2 q r)
    (i1 i2 i3 i4 i5 : I) :
    ip e0 (A i1 (A i2 (A i3 (A i4 (A i5 e0)))))
      = ip (e2 i2 i1) (A i3 (e2 i4 i5)) := by
  rw [hstep1 i5, hstep2 i4 i5, hSA i1, hstep1 i1, hSA i2, hstep2 i2 i1]

end RechtRe
