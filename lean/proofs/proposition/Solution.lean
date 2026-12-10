-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.QuasiInjectiveCompositionRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro closure
  apply D5.S3.Combinatorics.QuasiInjectiveCompositionRefutation.result
  intro f g _ hg
  -- Odd inputs carry the original inner outputs. Even inputs distinguish multiples.
  let inner (n : ℕ) : ℕ := 2 * g n + 1
  let outer (n : ℕ) : ℂ :=
    if n % 2 = 0 then (n : ℂ) else (f (n / 2) : ℂ)
  have innerPositive (n : ℕ) (_hn : 1 ≤ n) : 1 ≤ inner n := by
    change 1 ≤ 2 * g n + 1
    omega
  have innerQuasi : pongsriiam_quasi_injective inner := by
    intro a b ha hb h
    apply hg a b ha hb
    intro n hn
    have hInner := h n hn
    change 2 * g (a * n) + 1 = 2 * g (b * n) + 1 at hInner
    omega
  have outerQuasi : pongsriiam_quasi_injective outer := by
    intro a b _ _ h
    have hEven := h 2 (by decide)
    have evenA : (a * 2) % 2 = 0 := by omega
    have evenB : (b * 2) % 2 = 0 := by omega
    have hCasts : ((a * 2 : ℕ) : ℂ) = ((b * 2 : ℕ) : ℂ) := by
      simpa only [outer, evenA, evenB, if_true] using hEven
    have hNats : a * 2 = b * 2 := by
      exact_mod_cast hCasts
    omega
  have decode (n : ℕ) : outer (inner n) = (f (g n) : ℂ) := by
    have odd : (2 * g n + 1) % 2 ≠ 0 := by omega
    have half : (2 * g n + 1) / 2 = g n := by omega
    simp only [outer, inner, odd, if_false, half]
  intro a b ha hb h
  apply closure outer inner innerPositive outerQuasi innerQuasi a b ha hb
  intro n hn
  change outer (inner (a * n)) = outer (inner (b * n))
  rw [decode, decode]
  exact congrArg (fun x : ℕ => (x : ℂ)) (h n hn)
