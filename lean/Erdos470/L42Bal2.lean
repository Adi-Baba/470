import Erdos470.L42A1Bal
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity

/-!
Wave-5 W5-E scratch (imports integrated `Erdos470.L42A1Bal`):
(4,7,7) simultaneous split identity `D·δ(C)+7=16σ(C)(σ(D)-D)`, δ/β
prime-power formulas, cross-prime non-divisibility, mod-3 exponent
filters for (4,7,7), forbidden prime pairs (5,7),(5,11),(5,13),(5,17)
at all exponents above the RE minima, and the β≥7,m>100 package
(`β(2m-1)=2σ(n)-r`, remainder determination, `202β≤3n`,
`3β∣2σ(n)-r-β`, `q∤σ(p^a)`). No project files edited.
-/
namespace Erdos470

theorem sum_neg_one_pow_zmod3 (a : ℕ) :
    (∑ i ∈ Finset.range (a + 1), (-1 : ZMod 3) ^ i) = if Even a then 1 else 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases ha : Even a
    · have hna : ¬ Even (a + 1) := by
        rw [Nat.even_add_one]; exact fun h => h ha
      rw [if_pos ha, if_neg hna, neg_one_pow_eq_ite, if_neg hna]
      simp
    · have hea : Even (a + 1) := Nat.even_add_one.mpr ha
      rw [if_neg ha, if_pos hea, neg_one_pow_eq_ite, if_pos hea]
      simp

theorem sigma_prime_pow_cast_zmod3_one {p a : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ((sigma (p ^ a) : ℕ) : ZMod 3) = ((a + 1 : ℕ) : ZMod 3) := by
  have hcast : ((sigma (p ^ a) : ℕ) : ZMod 3)
      = ∑ i ∈ Finset.range (a + 1), ((p : ZMod 3) ^ i) := by
    rw [sigma_prime_pow_sum hp]
    push_cast
    rfl
  have hp1 : (p : ZMod 3) = 1 := by
    have h : (p : ZMod 3) = ((1 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff]; exact hp3
    simpa using h
  rw [hcast, hp1]
  simp

theorem sigma_prime_pow_cast_zmod3_negone {p a : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2) :
    ((sigma (p ^ a) : ℕ) : ZMod 3) = if Even a then 1 else 0 := by
  have hcast : ((sigma (p ^ a) : ℕ) : ZMod 3)
      = ∑ i ∈ Finset.range (a + 1), ((p : ZMod 3) ^ i) := by
    rw [sigma_prime_pow_sum hp]
    push_cast
    rfl
  have hp2 : (p : ZMod 3) = -1 := by
    have h : (p : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
      rw [ZMod.natCast_eq_natCast_iff]; exact hp3
    rw [h]; decide
  rw [hcast, hp2]
  exact sum_neg_one_pow_zmod3 a

theorem even_of_sigma_prime_pow_not_dvd_three {p a : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (h : ¬ (3 ∣ sigma (p ^ a))) : Even a := by
  by_contra hna
  have hcast := sigma_prime_pow_cast_zmod3_negone (p := p) (a := a) hp hp3
  rw [if_neg hna] at hcast
  have hdvd : (3 : ℕ) ∣ sigma (p ^ a) := (CharP.cast_eq_zero_iff (ZMod 3) 3 _).mp hcast
  exact h hdvd

theorem ne_two_of_sigma_prime_pow_not_dvd_three {p a : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (h : ¬ (3 ∣ sigma (p ^ a))) : a % 3 ≠ 2 := by
  intro ha
  have hcast := sigma_prime_pow_cast_zmod3_one (p := p) (a := a) hp hp3
  have hdvd1 : (3 : ℕ) ∣ a + 1 := by omega
  have hcast0 : ((a + 1 : ℕ) : ZMod 3) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod 3) 3 _).mpr hdvd1
  rw [hcast0] at hcast
  have hdvd : (3 : ℕ) ∣ sigma (p ^ a) := (CharP.cast_eq_zero_iff (ZMod 3) 3 _).mp hcast
  exact h hdvd

/-- `δ(t) = 21t - 16σ(t)` for the (4,7,7) equation. -/
def delta4477 (t : ℕ) : ℤ := 21 * (t : ℤ) - 16 * (sigma t : ℤ)

theorem le_sigma_self {C : ℕ} (hC : C ≠ 0) : C ≤ sigma C := by
  unfold sigma
  exact Finset.single_le_sum (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors.mpr ⟨dvd_refl _, hC⟩)

theorem a4477_three_not_dvd_sigma {n : ℕ} (hEq : 16 * sigma n = 21 * n + 7) :
    ¬ (3 ∣ sigma n) := by
  rintro ⟨k, hk⟩
  rw [hk] at hEq
  omega

theorem a4477_prime_dvd_imp_eq_seven {n p : ℕ} (hp : p.Prime)
    (hEq : 16 * sigma n = 21 * n + 7) (hpn : p ∣ n) (hps : p ∣ sigma n) : p = 7 := by
  have hgcd : p ∣ Nat.gcd (sigma n) n := Nat.dvd_gcd hps hpn
  have h7 : p ∣ 7 := dvd_trans hgcd (a4477_gcd_dvd_seven hEq)
  exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7

theorem a4477_prime_dvd_not_dvd_sigma {n p : ℕ} (hp : p.Prime) (hp7 : p ≠ 7)
    (hEq : 16 * sigma n = 21 * n + 7) (hpn : p ∣ n) : ¬ (p ∣ sigma n) :=
  fun hps => hp7 (a4477_prime_dvd_imp_eq_seven hp hEq hpn hps)

theorem delta4477_prime_pow_mul {p a : ℕ} (hp : p.Prime) :
    ((p : ℤ) - 1) * delta4477 (p ^ a) = (p : ℤ) ^ a * (5 * (p : ℤ) - 21) + 16 := by
  have hgeom := prime_pow_sigma_mul hp a
  unfold delta4477
  have hcast : ((p ^ a : ℕ) : ℤ) = (p : ℤ) ^ a := by push_cast; ring
  rw [hcast]
  linear_combination -16 * hgeom

theorem delta4477_prime_pow_pos {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (_ha : 1 ≤ a) :
    0 < delta4477 (p ^ a) := by
  have hformula := delta4477_prime_pow_mul hp (p := p) (a := a)
  have hp0 : (0 : ℤ) < (p : ℤ) ^ a := pow_pos (by exact_mod_cast hp.pos) a
  have hp5Z : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
  have hpos : 0 < (p : ℤ) ^ a * (5 * (p : ℤ) - 21) + 16 := by
    have hprod : 0 < (p : ℤ) ^ a * (5 * (p : ℤ) - 21) :=
      mul_pos hp0 (by linarith)
    linarith
  have hp1 : (0 : ℤ) < (p : ℤ) - 1 := by
    have h2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    linarith
  exact (mul_pos_iff_of_pos_left hp1).mp (by rw [hformula]; exact hpos)

theorem beta_prime_pow_mul {p a : ℕ} (hp : p.Prime) :
    ((p : ℤ) - 1) * beta (p ^ a) = (p : ℤ) ^ a * ((p : ℤ) - 3) + 2 := by
  have hgeom := prime_pow_sigma_mul hp a
  unfold beta
  have hcast : ((p ^ a : ℕ) : ℤ) = (p : ℤ) ^ a := by push_cast; ring
  rw [hcast]
  linear_combination -2 * hgeom

theorem a4477_split_identity {C D n : ℕ} (hcop : Nat.Coprime C D) (hn : n = C * D)
    (hEq : 16 * sigma n = 21 * n + 7) :
    (D : ℤ) * delta4477 C + 7
      = 16 * (sigma C : ℤ) * ((sigma D : ℤ) - (D : ℤ)) := by
  have hsig : sigma n = sigma C * sigma D := by
    rw [hn]; exact sigma_mul_of_coprime hcop
  have hEqZ : (16 : ℤ) * (sigma C : ℤ) * (sigma D : ℤ) = 21 * (C : ℤ) * (D : ℤ) + 7 := by
    rw [hsig, hn] at hEq
    have hc : ((16 * (sigma C * sigma D) : ℕ) : ℤ) = ((21 * (C * D) + 7 : ℕ) : ℤ) := by
      exact_mod_cast hEq
    push_cast at hc
    linear_combination hc
  unfold delta4477
  linear_combination -hEqZ

theorem a4477_delta_pos_of_split {C D n : ℕ} (hcop : Nat.Coprime C D) (hn : n = C * D)
    (hEq : 16 * sigma n = 21 * n + 7) (hC : C ≠ 0) (hD : 1 < D) :
    0 < delta4477 C := by
  have hid := a4477_split_identity hcop hn hEq
  have hσDnat : D + 1 ≤ sigma D := sigma_ge_add_one hD
  have hσD : (1 : ℤ) ≤ (sigma D : ℤ) - (D : ℤ) := by
    have hc : ((D + 1 : ℕ) : ℤ) ≤ (sigma D : ℤ) := by exact_mod_cast hσDnat
    push_cast at hc
    linarith
  have hσC : (1 : ℤ) ≤ (sigma C : ℤ) := by
    have hpos : 0 < sigma C := sigma_pos C hC
    exact_mod_cast hpos
  have hprod : (16 : ℤ) ≤ 16 * (sigma C : ℤ) * ((sigma D : ℤ) - (D : ℤ)) := by
    have h1 : (1 : ℤ) ≤ (sigma C : ℤ) * ((sigma D : ℤ) - (D : ℤ)) :=
      one_le_mul_of_one_le_of_one_le hσC hσD
    linarith
  have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast (by omega : 0 < D)
  have hmul : 0 < (D : ℤ) * delta4477 C := by linarith [hid, hprod]
  exact (mul_pos_iff_of_pos_left hDpos).mp hmul

theorem a4477_exponent_even_of_coprime {n p a C : ℕ} (hp : p.Prime) (hp3 : p % 3 = 2)
    (hn : n = p ^ a * C) (hcop : Nat.Coprime (p ^ a) C)
    (hEq : 16 * sigma n = 21 * n + 7) : Even a := by
  have h3n : ¬ (3 ∣ sigma n) := a4477_three_not_dvd_sigma hEq
  have hsig : sigma n = sigma (p ^ a) * sigma C := by
    rw [hn]; exact sigma_mul_of_coprime hcop
  have h3pa : ¬ (3 ∣ sigma (p ^ a)) := by
    intro hd
    apply h3n
    rw [hsig]
    exact dvd_mul_of_dvd_left hd _
  exact even_of_sigma_prime_pow_not_dvd_three hp hp3 h3pa

theorem a4477_exponent_ne_two_of_coprime {n p a C : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hn : n = p ^ a * C) (hcop : Nat.Coprime (p ^ a) C)
    (hEq : 16 * sigma n = 21 * n + 7) : a % 3 ≠ 2 := by
  have h3n : ¬ (3 ∣ sigma n) := a4477_three_not_dvd_sigma hEq
  have hsig : sigma n = sigma (p ^ a) * sigma C := by
    rw [hn]; exact sigma_mul_of_coprime hcop
  have h3pa : ¬ (3 ∣ sigma (p ^ a)) := by
    intro hd
    apply h3n
    rw [hsig]
    exact dvd_mul_of_dvd_left hd _
  exact ne_two_of_sigma_prime_pow_not_dvd_three hp hp3 h3pa

theorem sigma_prime_pow_ge {p a b : ℕ} (hp : p.Prime) (hb : b ≤ a) :
    sigma (p ^ b) * p ^ (a - b) ≤ sigma (p ^ a) := by
  rw [sigma_prime_pow_sum hp, sigma_prime_pow_sum hp, Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.range (b + 1), p ^ j * p ^ (a - b) = p ^ (j + (a - b)) := by
    intro j _
    rw [← pow_add]
  rw [Finset.sum_congr rfl hterm]
  have himage : (∀ x ∈ Finset.range (b + 1), ∀ y ∈ Finset.range (b + 1),
      x + (a - b) = y + (a - b) → x = y) := by
    intro x _ y _ hxy
    omega
  have hsum_img : (∑ j ∈ Finset.range (b + 1), p ^ (j + (a - b)))
      = ∑ i ∈ (Finset.range (b + 1)).image (fun j => j + (a - b)), p ^ i := by
    rw [Finset.sum_image himage]
  rw [hsum_img]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_image, Finset.mem_range] at hi ⊢
    obtain ⟨j, hj, rfl⟩ := hi
    omega
  · intro i _ _
    exact Nat.zero_le _

theorem a4477_pair_lt_of_ge {p q a b a0 b0 : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha0 : a0 ≤ a) (hb0 : b0 ≤ b)
    (hlt : 21 * (p ^ a0) * (q ^ b0) + 7 < 16 * sigma (p ^ a0) * sigma (q ^ b0)) :
    21 * (p ^ a) * (q ^ b) + 7 < 16 * sigma (p ^ a) * sigma (q ^ b) := by
  have hX : sigma (p ^ a0) * p ^ (a - a0) ≤ sigma (p ^ a) :=
    sigma_prime_pow_ge hp ha0
  have hY : sigma (q ^ b0) * q ^ (b - b0) ≤ sigma (q ^ b) :=
    sigma_prime_pow_ge hq hb0
  have hprod : (sigma (p ^ a0) * sigma (q ^ b0)) * (p ^ (a - a0) * q ^ (b - b0))
      ≤ sigma (p ^ a) * sigma (q ^ b) := by
    have hmul := Nat.mul_le_mul hX hY
    calc (sigma (p ^ a0) * sigma (q ^ b0)) * (p ^ (a - a0) * q ^ (b - b0))
        = (sigma (p ^ a0) * p ^ (a - a0)) * (sigma (q ^ b0) * q ^ (b - b0)) := by ring
      _ ≤ sigma (p ^ a) * sigma (q ^ b) := hmul
  have hXY : ((p ^ a0) * (q ^ b0)) * (p ^ (a - a0) * q ^ (b - b0)) = (p ^ a) * (q ^ b) := by
    have e1 : (p ^ a0) * p ^ (a - a0) = p ^ a := by
      rw [← pow_add, Nat.add_sub_cancel' ha0]
    have e2 : (q ^ b0) * q ^ (b - b0) = q ^ b := by
      rw [← pow_add, Nat.add_sub_cancel' hb0]
    calc ((p ^ a0) * (q ^ b0)) * (p ^ (a - a0) * q ^ (b - b0))
        = ((p ^ a0) * p ^ (a - a0)) * ((q ^ b0) * q ^ (b - b0)) := by ring
      _ = (p ^ a) * (q ^ b) := by rw [e1, e2]
  have hMpos : 0 < p ^ (a - a0) * q ^ (b - b0) :=
    Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have hM1 : 1 ≤ p ^ (a - a0) * q ^ (b - b0) := hMpos
  have hkey : (21 * (p ^ a0) * (q ^ b0) + 7) * (p ^ (a - a0) * q ^ (b - b0))
      < (16 * sigma (p ^ a0) * sigma (q ^ b0)) * (p ^ (a - a0) * q ^ (b - b0)) :=
    mul_lt_mul_of_pos_right hlt hMpos
  have hprod16 : (16 * sigma (p ^ a0) * sigma (q ^ b0)) * (p ^ (a - a0) * q ^ (b - b0))
      ≤ 16 * sigma (p ^ a) * sigma (q ^ b) := by
    have hmul := Nat.mul_le_mul_left 16 hprod
    calc (16 * sigma (p ^ a0) * sigma (q ^ b0)) * (p ^ (a - a0) * q ^ (b - b0))
        = 16 * ((sigma (p ^ a0) * sigma (q ^ b0)) * (p ^ (a - a0) * q ^ (b - b0))) := by ring
      _ ≤ 16 * (sigma (p ^ a) * sigma (q ^ b)) := hmul
      _ = 16 * sigma (p ^ a) * sigma (q ^ b) := by ring
  have hle : 21 * (p ^ a) * (q ^ b) + 7
      ≤ (21 * (p ^ a0) * (q ^ b0) + 7) * (p ^ (a - a0) * q ^ (b - b0)) := by
    have h7 : (7 : ℕ) ≤ 7 * (p ^ (a - a0) * q ^ (b - b0)) := by
      calc (7 : ℕ) = 7 * 1 := by ring
        _ ≤ 7 * (p ^ (a - a0) * q ^ (b - b0)) := Nat.mul_le_mul_left 7 hM1
    nlinarith [hXY, h7]
  exact lt_of_le_of_lt hle (lt_of_lt_of_le hkey hprod16)

theorem a4477_not_coprime_factor_pair {n X Y C : ℕ} (hEq : 16 * sigma n = 21 * n + 7)
    (hn : n = X * (Y * C)) (hcopX : Nat.Coprime X (Y * C)) (hcopY : Nat.Coprime Y C)
    (hC : C ≠ 0) (hlt : 21 * X * Y + 7 < 16 * sigma X * sigma Y) : False := by
  have hsig : sigma n = sigma X * (sigma Y * sigma C) := by
    rw [hn, sigma_mul_of_coprime hcopX, sigma_mul_of_coprime hcopY]
  have hCpos : 0 < C := Nat.pos_of_ne_zero hC
  have hσC : C ≤ sigma C := le_sigma_self hC
  have hle1 : 21 * n + 7 ≤ (21 * X * Y + 7) * C := by
    rw [hn]
    nlinarith [hCpos]
  have hlt2 : (21 * X * Y + 7) * C < 16 * sigma n := by
    have hstep : (21 * X * Y + 7) * C < (16 * sigma X * sigma Y) * C :=
      mul_lt_mul_of_pos_right hlt hCpos
    have hle2 : (16 * sigma X * sigma Y) * C ≤ 16 * sigma n := by
      have hmul := mul_le_mul_of_nonneg_left hσC (Nat.zero_le (16 * sigma X * sigma Y))
      refine le_trans hmul (le_of_eq ?_)
      rw [hsig]
      ring
    exact lt_of_lt_of_le hstep hle2
  have hlt3 : 21 * n + 7 < 16 * sigma n := lt_of_le_of_lt hle1 hlt2
  rw [hEq] at hlt3
  exact lt_irrefl _ hlt3

theorem sigma_25_eq : sigma 25 = 31 := by
  rw [show (25 : ℕ) = 5 ^ 2 by norm_num, sigma_prime_pow_sum (by decide)]
  norm_num [Finset.sum_range_succ]

theorem sigma_121_eq : sigma 121 = 133 := by
  rw [show (121 : ℕ) = 11 ^ 2 by norm_num, sigma_prime_pow_sum (by decide)]
  norm_num [Finset.sum_range_succ]

theorem sigma_289_eq : sigma 289 = 307 := by
  rw [show (289 : ℕ) = 17 ^ 2 by norm_num, sigma_prime_pow_sum (by decide)]
  norm_num [Finset.sum_range_succ]

theorem a4477_not_25_121 {n C : ℕ} (hEq : 16 * sigma n = 21 * n + 7)
    (hn : n = 25 * (121 * C)) (hcop1 : Nat.Coprime 25 (121 * C))
    (hcop2 : Nat.Coprime 121 C) (hC : C ≠ 0) : False :=
  a4477_not_coprime_factor_pair hEq hn hcop1 hcop2 hC (by rw [sigma_25_eq, sigma_121_eq]; norm_num)

theorem a4477_not_25_7 {n C : ℕ} (hEq : 16 * sigma n = 21 * n + 7)
    (hn : n = 25 * (7 * C)) (hcop1 : Nat.Coprime 25 (7 * C))
    (hcop2 : Nat.Coprime 7 C) (hC : C ≠ 0) : False :=
  a4477_not_coprime_factor_pair hEq hn hcop1 hcop2 hC (by
    rw [sigma_25_eq, sigma_prime 7 (by decide)]; norm_num)

theorem a4477_not_25_289 {n C : ℕ} (hEq : 16 * sigma n = 21 * n + 7)
    (hn : n = 25 * (289 * C)) (hcop1 : Nat.Coprime 25 (289 * C))
    (hcop2 : Nat.Coprime 289 C) (hC : C ≠ 0) : False :=
  a4477_not_coprime_factor_pair hEq hn hcop1 hcop2 hC (by rw [sigma_25_eq, sigma_289_eq]; norm_num)

theorem a4477_not_5_7_of_ge {n a b C : ℕ} (hEq : 16 * sigma n = 21 * n + 7)
    (hn : n = (5 ^ a) * ((7 ^ b) * C)) (hcop1 : Nat.Coprime (5 ^ a) ((7 ^ b) * C))
    (hcop2 : Nat.Coprime (7 ^ b) C) (hC : C ≠ 0) (ha : 2 ≤ a) (hb : 1 ≤ b) : False := by
  have hlt : 21 * (5 : ℕ) ^ a * (7 : ℕ) ^ b + 7
      < 16 * sigma ((5 : ℕ) ^ a) * sigma ((7 : ℕ) ^ b) := by
    apply a4477_pair_lt_of_ge (by decide) (by decide) ha hb
    rw [show ((5 : ℕ) ^ 2) = 25 by norm_num, show ((7 : ℕ) ^ 1) = 7 by norm_num,
      sigma_25_eq, sigma_prime 7 (by decide)]
    norm_num
  exact a4477_not_coprime_factor_pair hEq hn hcop1 hcop2 hC hlt

theorem a4477_not_5_11_of_ge {n a b C : ℕ} (hEq : 16 * sigma n = 21 * n + 7)
    (hn : n = (5 ^ a) * ((11 ^ b) * C)) (hcop1 : Nat.Coprime (5 ^ a) ((11 ^ b) * C))
    (hcop2 : Nat.Coprime (11 ^ b) C) (hC : C ≠ 0) (ha : 2 ≤ a) (hb : 2 ≤ b) : False := by
  have hlt : 21 * (5 : ℕ) ^ a * (11 : ℕ) ^ b + 7
      < 16 * sigma ((5 : ℕ) ^ a) * sigma ((11 : ℕ) ^ b) := by
    apply a4477_pair_lt_of_ge (by decide) (by decide) ha hb
    rw [show ((5 : ℕ) ^ 2) = 25 by norm_num, show ((11 : ℕ) ^ 2) = 121 by norm_num,
      sigma_25_eq, sigma_121_eq]
    norm_num
  exact a4477_not_coprime_factor_pair hEq hn hcop1 hcop2 hC hlt

theorem a4477_not_5_13_of_ge {n a b C : ℕ} (hEq : 16 * sigma n = 21 * n + 7)
    (hn : n = (5 ^ a) * ((13 ^ b) * C)) (hcop1 : Nat.Coprime (5 ^ a) ((13 ^ b) * C))
    (hcop2 : Nat.Coprime (13 ^ b) C) (hC : C ≠ 0) (ha : 2 ≤ a) (hb : 1 ≤ b) : False := by
  have hlt : 21 * (5 : ℕ) ^ a * (13 : ℕ) ^ b + 7
      < 16 * sigma ((5 : ℕ) ^ a) * sigma ((13 : ℕ) ^ b) := by
    apply a4477_pair_lt_of_ge (by decide) (by decide) ha hb
    rw [show ((5 : ℕ) ^ 2) = 25 by norm_num, show ((13 : ℕ) ^ 1) = 13 by norm_num,
      sigma_25_eq, sigma_prime 13 (by decide)]
    norm_num
  exact a4477_not_coprime_factor_pair hEq hn hcop1 hcop2 hC hlt

theorem a4477_not_5_17_of_ge {n a b C : ℕ} (hEq : 16 * sigma n = 21 * n + 7)
    (hn : n = (5 ^ a) * ((17 ^ b) * C)) (hcop1 : Nat.Coprime (5 ^ a) ((17 ^ b) * C))
    (hcop2 : Nat.Coprime (17 ^ b) C) (hC : C ≠ 0) (ha : 2 ≤ a) (hb : 2 ≤ b) : False := by
  have hlt : 21 * (5 : ℕ) ^ a * (17 : ℕ) ^ b + 7
      < 16 * sigma ((5 : ℕ) ^ a) * sigma ((17 : ℕ) ^ b) := by
    apply a4477_pair_lt_of_ge (by decide) (by decide) ha hb
    rw [show ((5 : ℕ) ^ 2) = 25 by norm_num, show ((17 : ℕ) ^ 2) = 289 by norm_num,
      sigma_25_eq, sigma_289_eq]
    norm_num
  exact a4477_not_coprime_factor_pair hEq hn hcop1 hcop2 hC hlt

theorem beta_split_identity {C D n : ℕ} (hcop : Nat.Coprime C D) (hn : n = C * D) :
    (D : ℤ) * beta C = beta n + 2 * (sigma C : ℤ) * ((sigma D : ℤ) - (D : ℤ)) := by
  have hsig : sigma n = sigma C * sigma D := by
    rw [hn]; exact sigma_mul_of_coprime hcop
  have hsigZ : (sigma n : ℤ) = (sigma C : ℤ) * (sigma D : ℤ) := by exact_mod_cast hsig
  have hnZ : (n : ℤ) = (C : ℤ) * (D : ℤ) := by rw [hn]; push_cast; ring
  unfold beta
  rw [hsigZ, hnZ]
  ring

theorem beta_pos_of_split {C D n : ℕ} (hcop : Nat.Coprime C D) (hn : n = C * D)
    (hC : C ≠ 0) (hD : 1 < D) (hβn : 0 < beta n) : 0 < beta C := by
  have hid := beta_split_identity hcop hn
  have hσDnat : D + 1 ≤ sigma D := sigma_ge_add_one hD
  have hσD : (1 : ℤ) ≤ (sigma D : ℤ) - (D : ℤ) := by
    have hc : ((D + 1 : ℕ) : ℤ) ≤ (sigma D : ℤ) := by exact_mod_cast hσDnat
    push_cast at hc
    linarith
  have hσC : (1 : ℤ) ≤ (sigma C : ℤ) := by
    have hpos : 0 < sigma C := sigma_pos C hC
    exact_mod_cast hpos
  have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast (by omega : 0 < D)
  have hmul : 0 < (D : ℤ) * beta C := by
    have hprod : (0 : ℤ) < 2 * (sigma C : ℤ) * ((sigma D : ℤ) - (D : ℤ)) := by
      have h1 : (0 : ℤ) < (sigma C : ℤ) * ((sigma D : ℤ) - (D : ℤ)) :=
        mul_pos (by linarith) (by linarith)
      linarith
    linarith [hid, hβn, hprod]
  exact (mul_pos_iff_of_pos_left hDpos).mp hmul

theorem a1_three_n_eq_beta {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hn : ¬ (3 ∣ n))
    (hm : 0 < m) : (3 : ℤ) * (n : ℤ) = 2 * beta n * (m : ℤ) + (r : ℤ) := by
  have hkey := quasiMiss_deficiency h hm
  rw [a1_deficiency hn] at hkey
  push_cast at hkey
  linarith

theorem a1_beta_mul_two_mul_sub_one {n r m : ℕ} (h : QuasiMiss (3 * n) r m)
    (hn : ¬ (3 ∣ n)) (hm : 0 < m) :
    beta n * (2 * (m : ℤ) - 1) = 2 * (sigma n : ℤ) - (r : ℤ) := by
  have hmaster := a1_master h hn
  have hZ : 4 * (m : ℤ) * (sigma n : ℤ)
      = 3 * (2 * (m : ℤ) - 1) * (n : ℤ) + (r : ℤ) := by
    have hc : ((4 * m * sigma n : ℕ) : ℤ) = ((3 * (2 * m - 1) * n + r : ℕ) : ℤ) := by
      exact_mod_cast hmaster
    have hm2 : ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 * m)]; push_cast; ring
    push_cast [hm2] at hc
    linear_combination hc
  unfold beta
  linear_combination -hZ

theorem a1_beta_ge_seven_remainder {n r m : ℕ} (h : QuasiMiss (3 * n) r m)
    (hn : ¬ (3 ∣ n)) (hm : 0 < m) (hβ : 7 ≤ beta n) (hr : r < 13) :
    (3 * (n : ℤ)) % (2 * beta n) = (r : ℤ) := by
  have hB := a1_three_n_eq_beta h hn hm
  have h3n : (3 : ℤ) * (n : ℤ) = (r : ℤ) + (2 * beta n) * (m : ℤ) := by
    linear_combination hB
  rw [h3n, Int.add_mul_emod_self_left]
  have hrZ : (r : ℤ) ≤ 12 := by exact_mod_cast (by omega : r ≤ 12)
  exact Int.emod_eq_of_lt (by exact_mod_cast Nat.zero_le r) (by linarith)

theorem a1_beta_bound_of_m_gt_100 {n r m : ℕ} (h : QuasiMiss (3 * n) r m)
    (hn : ¬ (3 ∣ n)) (hm : 0 < m) (hβ : 0 ≤ beta n) (hm100 : 100 < m) :
    202 * beta n ≤ 3 * (n : ℤ) := by
  have hB := a1_three_n_eq_beta h hn hm
  have hm101 : (101 : ℤ) ≤ (m : ℤ) := by exact_mod_cast (by omega : 101 ≤ m)
  have hle : 2 * beta n * 101 ≤ 2 * beta n * (m : ℤ) :=
    mul_le_mul_of_nonneg_left hm101 (by linarith)
  have hr0 : (0 : ℤ) ≤ (r : ℤ) := by exact_mod_cast Nat.zero_le r
  linarith

theorem a1_three_beta_dvd {n r m : ℕ} (h : QuasiMiss (3 * n) r m) (hn : ¬ (3 ∣ n))
    (hm : 3 ≤ m) (h3m : ¬ (3 : ℕ) ∣ m) (hq : (2 * m - 1).Prime) :
    (3 * beta n) ∣ (2 * (sigma n : ℤ) - (r : ℤ) - beta n) := by
  have hmmod : m % 3 = 1 := qprime_m_mod_three_eq_one hm hq h3m
  obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 3 * t + 1 := ⟨m / 3, by omega⟩
  have hβq := a1_beta_mul_two_mul_sub_one h hn (by omega)
  refine ⟨2 * (t : ℤ), ?_⟩
  rw [ht] at hβq
  push_cast at hβq
  linear_combination -hβq

theorem a1_q_not_dvd_sigma_prime_pow {n r m p a C : ℕ} (h : QuasiMiss (3 * n) r m)
    (_hn : ¬ (3 ∣ n)) (hm : 3 ≤ m) (h3m : ¬ (3 : ℕ) ∣ m) (hq : (2 * m - 1).Prime)
    (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) (hnot : ¬ (m = 4 ∧ r = 7))
    (hp : p.Prime) (hp3 : p ≠ 3) (ha : 0 < a) (hne : n = p ^ a * C)
    (hcop : Nat.Coprime (p ^ a) C) :
    ¬ ((2 * m - 1) ∣ sigma (p ^ a)) := by
  intro hdvd
  have hpcop : Nat.Coprime p (3 * C) := by
    rw [(Nat.Prime.coprime_iff_not_dvd hp)]
    intro hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h3 | hC
    · exact hp3 (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3).symm ▸ rfl)
    · have hpgcd : p ∣ Nat.gcd (p ^ a) C :=
        Nat.dvd_gcd (dvd_pow_self p (by omega : a ≠ 0)) hC
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at hpgcd
      have hle : p ≤ 1 := Nat.le_of_dvd (by norm_num) hpgcd
      have h2 := hp.two_le
      omega
  have hcopM : Nat.Coprime (p ^ a) (3 * C) := Nat.Coprime.pow_left a hpcop
  have hM : QuasiMiss (p ^ a * (3 * C)) r m := by
    have heq : p ^ a * (3 * C) = 3 * n := by rw [hne]; ring
    rw [heq]
    exact h
  obtain ⟨hm4, hr7, -⟩ := qprime_dvd_sigma_imp_of_coprime hcopM hM hq hm h3m hr hdvd
  exact hnot ⟨hm4, hr7⟩

theorem a1_q_not_dvd_sigma_prime_pow_m_gt_100 {n r m p a C : ℕ}
    (h : QuasiMiss (3 * n) r m) (hn : ¬ (3 ∣ n)) (hm : 3 ≤ m) (h3m : ¬ (3 : ℕ) ∣ m)
    (hq : (2 * m - 1).Prime) (hr : r = 1 ∨ r = 5 ∨ r = 7 ∨ r = 11) (hm100 : 100 < m)
    (hp : p.Prime) (hp3 : p ≠ 3) (ha : 0 < a) (hne : n = p ^ a * C)
    (hcop : Nat.Coprime (p ^ a) C) :
    ¬ ((2 * m - 1) ∣ sigma (p ^ a)) :=
  a1_q_not_dvd_sigma_prime_pow h hn hm h3m hq hr (by rintro ⟨h4, -⟩; omega) hp hp3 ha hne hcop

end Erdos470
