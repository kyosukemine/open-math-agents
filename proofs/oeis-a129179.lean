import OMAStatements.S_oeis_a129179

-- Problem: A129179: Kurkov's recurrence for Schroeder paths by area
-- Upstream: statements/oeis-a129179.lean (declaration OMA.S_oeis_a129179.main)
-- Credit: @kyosukemine

namespace OMA.S_oeis_a129179_Proof

open Polynomial OMA.S_oeis_a129179

/-- Auxiliary polynomials: coefficient of z^n in Prod_{r=0}^h G(X^(2r) z). -/
noncomputable def P : ℕ → ℕ → ℕ[X]
  | n, 0 => g n
  | n, h + 1 => ∑ i ∈ Finset.range (n + 1), X ^ (2 * (h + 1) * i) * g i * P (n - i) h

lemma P_zero (h : ℕ) : P 0 h = 1 := by
  induction h with
  | zero => simp [P, g]
  | succ h ih => simp [P, g, ih]

lemma g_succ_range (n : ℕ) :
    g (n + 1) = g n + X * ∑ i ∈ Finset.range (n + 1), X ^ (2 * i) * g i * g (n - i) := by
  conv_lhs => unfold g
  rw [Fin.sum_univ_eq_sum_range (fun i => X ^ (2 * i) * g i * g (n - i)) (n + 1)]

lemma P_succ_zero (n : ℕ) :
    P (n + 1) 0 = P n 0 + X * P n 1 := by
  simp only [P]
  exact g_succ_range n

lemma P_succ_succ (n h : ℕ) :
    P (n + 1) (h + 1) =
      P (n + 1) h + X ^ (2 * (h + 1)) * P n (h + 1) + X ^ (2 * (h + 1) + 1) * P n (h + 2) := by
  conv_lhs => unfold P
  rw [Finset.sum_range_succ']
  have hg0 : g 0 = 1 := by simp [g]
  simp only [mul_zero, pow_zero, one_mul, Nat.sub_zero, hg0]
  rw [add_comm (∑ _ ∈ _, _) (P (n + 1) h), add_assoc]
  congr 1
  have hterm : ∀ i ∈ Finset.range (n + 1),
      X ^ (2 * (h + 1) * (i + 1)) * g (i + 1) * P (n + 1 - (i + 1)) h =
      X ^ (2 * (h + 1)) * (X ^ (2 * (h + 1) * i) * g i * P (n - i) h) +
      X ^ (2 * (h + 1) + 1) *
        ∑ j ∈ Finset.range (i + 1),
          X ^ (2 * (h + 2) * j) * g j * (X ^ (2 * (h + 1) * (i - j)) * g (i - j) * P (n - i) h) := by
    intro i _
    rw [g_succ_range, Nat.succ_sub_succ_eq_sub, mul_add, add_mul]
    congr 1
    · have hp : 2 * (h + 1) * (i + 1) = 2 * (h + 1) + 2 * (h + 1) * i := by ring
      rw [hp, pow_add]; ring
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hp : 2 * (h + 1) * (i + 1) + 1 + 2 * j =
          (2 * (h + 1) + 1) + 2 * (h + 2) * j + 2 * (h + 1) * (i - j) := by
        zify [hjle]
        ring
      have hpow : (X : ℕ[X]) ^ (2 * (h + 1) * (i + 1)) * X * X ^ (2 * j) =
          X ^ (2 * (h + 1) + 1) * X ^ (2 * (h + 2) * j) * X ^ (2 * (h + 1) * (i - j)) := by
        rw [← pow_succ, ← pow_add, ← pow_add, ← pow_add, hp]
      calc X ^ (2 * (h + 1) * (i + 1)) * (X * (X ^ (2 * j) * g j * g (i - j))) * P (n - i) h
          = (X ^ (2 * (h + 1) * (i + 1)) * X * X ^ (2 * j)) * g j * g (i - j) * P (n - i) h := by ring
        _ = (X ^ (2 * (h + 1) + 1) * X ^ (2 * (h + 2) * j) * X ^ (2 * (h + 1) * (i - j))) *
              g j * g (i - j) * P (n - i) h := by rw [hpow]
        _ = X ^ (2 * (h + 1) + 1) *
              (X ^ (2 * (h + 2) * j) * g j * (X ^ (2 * (h + 1) * (i - j)) * g (i - j) * P (n - i) h)) := by ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  congr 1
  rw [show P n (h + 2) =
      ∑ j ∈ Finset.range (n + 1), X ^ (2 * (h + 2) * j) * g j *
        ∑ k ∈ Finset.range (n - j + 1), X ^ (2 * (h + 1) * k) * g k * P (n - j - k) h from rfl]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ => (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ))
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    have hfst : p₁.2 = p₂.2 := congrArg Sigma.fst heq
    have hsnd : p₁.1 - p₁.2 = p₂.1 - p₂.2 := by
      simpa using congrArg Sigma.snd heq
    cases p₁; cases p₂
    simp only at hfst hsnd hp₁ hp₂
    congr <;> omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]; omega
    · cases q; simp
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - p.2 - (p.1 - p.2) = n - p.1 := by omega
    rw [hsub]

lemma P_succ_sum (n h : ℕ) :
    P (n + 1) h =
      ∑ j ∈ Finset.range (2 * h + 2), X ^ j * P n ((j + 1) / 2) := by
  induction h with
  | zero =>
    rw [P_succ_zero]
    simp [Finset.sum_range_succ]
  | succ h ih =>
    rw [P_succ_succ, ih]
    have h1 : 2 * (h + 1) + 2 = (2 * h + 2) + 2 := by omega
    conv_rhs => rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have hd1 : (2 * h + 2 + 1) / 2 = h + 1 := by omega
    have hd2 : (2 * h + 2 + 1 + 1) / 2 = h + 2 := by omega
    rw [hd1, hd2]
    ring

lemma R_eq_P (n : ℕ) : ∀ q : ℕ, R n q = P n ((q + 1) / 2) := by
  induction n with
  | zero =>
    intro q
    rw [R, P_zero]
  | succ n ih =>
    intro q
    rw [R, P_succ_sum]
    have hlim : q + q % 2 + 2 = 2 * ((q + 1) / 2) + 2 := by omega
    rw [hlim]
    apply Finset.sum_congr rfl
    intro j _
    rw [ih j]

end OMA.S_oeis_a129179_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a129179.main := by
  intro n k
  change (OMA.S_oeis_a129179.g n).coeff k = (OMA.S_oeis_a129179.R n 0).coeff k
  rw [OMA.S_oeis_a129179_Proof.R_eq_P n 0]
  rfl
