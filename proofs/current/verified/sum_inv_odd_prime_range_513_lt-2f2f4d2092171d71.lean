import Mathlib

-- simp.AI include begin: sum_inv_odd_prime_range_199_lt sha256=17baa397217e4fd700759f33dfe38dbcd4e9f764a6c2f5b07aa02e3565abe1fa
-- simp.AI include begin: sum_inv_odd_prime_range_138_lt sha256=5d997241d9d43f93ec371b0667ff01f03be8eeb552c206b2e7514b872655122a
theorem nth_of_count_138 (r : ℕ → Prop) [DecidablePred r] (i m : ℕ) (hm : r m)
    (hc : Nat.count r m = i) : Nat.nth r i = m := by
  rw [← hc]
  exact Nat.nth_count hm

set_option maxRecDepth 200000 in set_option maxHeartbeats 3000000 in
theorem sum_inv_odd_prime_range_138_lt :
    ∑ i ∈ Finset.range 138,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 5 / 3 - 4 / ((3 : ℚ) ^ 78) := by
  have e0 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 0 = 3 :=
    nth_of_count_138 _ 0 3 (by norm_num) (by decide)
  have e1 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 1 = 5 :=
    nth_of_count_138 _ 1 5 (by norm_num) (by decide)
  have e2 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 2 = 7 :=
    nth_of_count_138 _ 2 7 (by norm_num) (by decide)
  have e3 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 3 = 11 :=
    nth_of_count_138 _ 3 11 (by norm_num) (by decide)
  have e4 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 4 = 13 :=
    nth_of_count_138 _ 4 13 (by norm_num) (by decide)
  have e5 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 5 = 17 :=
    nth_of_count_138 _ 5 17 (by norm_num) (by decide)
  have e6 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 6 = 19 :=
    nth_of_count_138 _ 6 19 (by norm_num) (by decide)
  have e7 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 7 = 23 :=
    nth_of_count_138 _ 7 23 (by norm_num) (by decide)
  have e8 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 8 = 29 :=
    nth_of_count_138 _ 8 29 (by norm_num) (by decide)
  have e9 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 9 = 31 :=
    nth_of_count_138 _ 9 31 (by norm_num) (by decide)
  have e10 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 10 = 37 :=
    nth_of_count_138 _ 10 37 (by norm_num) (by decide)
  have e11 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 11 = 41 :=
    nth_of_count_138 _ 11 41 (by norm_num) (by decide)
  have e12 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 12 = 43 :=
    nth_of_count_138 _ 12 43 (by norm_num) (by decide)
  have e13 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 13 = 47 :=
    nth_of_count_138 _ 13 47 (by norm_num) (by decide)
  have e14 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 14 = 53 :=
    nth_of_count_138 _ 14 53 (by norm_num) (by decide)
  have e15 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 15 = 59 :=
    nth_of_count_138 _ 15 59 (by norm_num) (by decide)
  have e16 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 16 = 61 :=
    nth_of_count_138 _ 16 61 (by norm_num) (by decide)
  have e17 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 17 = 67 :=
    nth_of_count_138 _ 17 67 (by norm_num) (by decide)
  have e18 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 18 = 71 :=
    nth_of_count_138 _ 18 71 (by norm_num) (by decide)
  have e19 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 19 = 73 :=
    nth_of_count_138 _ 19 73 (by norm_num) (by decide)
  have e20 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 20 = 79 :=
    nth_of_count_138 _ 20 79 (by norm_num) (by decide)
  have e21 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 21 = 83 :=
    nth_of_count_138 _ 21 83 (by norm_num) (by decide)
  have e22 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 22 = 89 :=
    nth_of_count_138 _ 22 89 (by norm_num) (by decide)
  have e23 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 23 = 97 :=
    nth_of_count_138 _ 23 97 (by norm_num) (by decide)
  have e24 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 24 = 101 :=
    nth_of_count_138 _ 24 101 (by norm_num) (by decide)
  have e25 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 25 = 103 :=
    nth_of_count_138 _ 25 103 (by norm_num) (by decide)
  have e26 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 26 = 107 :=
    nth_of_count_138 _ 26 107 (by norm_num) (by decide)
  have e27 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 27 = 109 :=
    nth_of_count_138 _ 27 109 (by norm_num) (by decide)
  have e28 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 28 = 113 :=
    nth_of_count_138 _ 28 113 (by norm_num) (by decide)
  have e29 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 29 = 127 :=
    nth_of_count_138 _ 29 127 (by norm_num) (by decide)
  have e30 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 30 = 131 :=
    nth_of_count_138 _ 30 131 (by norm_num) (by decide)
  have e31 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 31 = 137 :=
    nth_of_count_138 _ 31 137 (by norm_num) (by decide)
  have e32 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 32 = 139 :=
    nth_of_count_138 _ 32 139 (by norm_num) (by decide)
  have e33 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 33 = 149 :=
    nth_of_count_138 _ 33 149 (by norm_num) (by decide)
  have e34 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 34 = 151 :=
    nth_of_count_138 _ 34 151 (by norm_num) (by decide)
  have e35 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 35 = 157 :=
    nth_of_count_138 _ 35 157 (by norm_num) (by decide)
  have e36 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 36 = 163 :=
    nth_of_count_138 _ 36 163 (by norm_num) (by decide)
  have e37 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 37 = 167 :=
    nth_of_count_138 _ 37 167 (by norm_num) (by decide)
  have e38 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 38 = 173 :=
    nth_of_count_138 _ 38 173 (by norm_num) (by decide)
  have e39 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 39 = 179 :=
    nth_of_count_138 _ 39 179 (by norm_num) (by decide)
  have e40 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 40 = 181 :=
    nth_of_count_138 _ 40 181 (by norm_num) (by decide)
  have e41 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 41 = 191 :=
    nth_of_count_138 _ 41 191 (by norm_num) (by decide)
  have e42 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 42 = 193 :=
    nth_of_count_138 _ 42 193 (by norm_num) (by decide)
  have e43 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 43 = 197 :=
    nth_of_count_138 _ 43 197 (by norm_num) (by decide)
  have e44 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 44 = 199 :=
    nth_of_count_138 _ 44 199 (by norm_num) (by decide)
  have e45 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 45 = 211 :=
    nth_of_count_138 _ 45 211 (by norm_num) (by decide)
  have e46 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 46 = 223 :=
    nth_of_count_138 _ 46 223 (by norm_num) (by decide)
  have e47 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 47 = 227 :=
    nth_of_count_138 _ 47 227 (by norm_num) (by decide)
  have e48 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 48 = 229 :=
    nth_of_count_138 _ 48 229 (by norm_num) (by decide)
  have e49 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 49 = 233 :=
    nth_of_count_138 _ 49 233 (by norm_num) (by decide)
  have e50 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 50 = 239 :=
    nth_of_count_138 _ 50 239 (by norm_num) (by decide)
  have e51 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 51 = 241 :=
    nth_of_count_138 _ 51 241 (by norm_num) (by decide)
  have e52 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 52 = 251 :=
    nth_of_count_138 _ 52 251 (by norm_num) (by decide)
  have e53 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 53 = 257 :=
    nth_of_count_138 _ 53 257 (by norm_num) (by decide)
  have e54 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 54 = 263 :=
    nth_of_count_138 _ 54 263 (by norm_num) (by decide)
  have e55 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 55 = 269 :=
    nth_of_count_138 _ 55 269 (by norm_num) (by decide)
  have e56 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 56 = 271 :=
    nth_of_count_138 _ 56 271 (by norm_num) (by decide)
  have e57 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 57 = 277 :=
    nth_of_count_138 _ 57 277 (by norm_num) (by decide)
  have e58 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 58 = 281 :=
    nth_of_count_138 _ 58 281 (by norm_num) (by decide)
  have e59 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 59 = 283 :=
    nth_of_count_138 _ 59 283 (by norm_num) (by decide)
  have e60 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 60 = 293 :=
    nth_of_count_138 _ 60 293 (by norm_num) (by decide)
  have e61 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 61 = 307 :=
    nth_of_count_138 _ 61 307 (by norm_num) (by decide)
  have e62 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 62 = 311 :=
    nth_of_count_138 _ 62 311 (by norm_num) (by decide)
  have e63 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 63 = 313 :=
    nth_of_count_138 _ 63 313 (by norm_num) (by decide)
  have e64 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 64 = 317 :=
    nth_of_count_138 _ 64 317 (by norm_num) (by decide)
  have e65 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 65 = 331 :=
    nth_of_count_138 _ 65 331 (by norm_num) (by decide)
  have e66 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 66 = 337 :=
    nth_of_count_138 _ 66 337 (by norm_num) (by decide)
  have e67 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 67 = 347 :=
    nth_of_count_138 _ 67 347 (by norm_num) (by decide)
  have e68 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 68 = 349 :=
    nth_of_count_138 _ 68 349 (by norm_num) (by decide)
  have e69 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 69 = 353 :=
    nth_of_count_138 _ 69 353 (by norm_num) (by decide)
  have e70 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 70 = 359 :=
    nth_of_count_138 _ 70 359 (by norm_num) (by decide)
  have e71 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 71 = 367 :=
    nth_of_count_138 _ 71 367 (by norm_num) (by decide)
  have e72 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 72 = 373 :=
    nth_of_count_138 _ 72 373 (by norm_num) (by decide)
  have e73 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 73 = 379 :=
    nth_of_count_138 _ 73 379 (by norm_num) (by decide)
  have e74 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 74 = 383 :=
    nth_of_count_138 _ 74 383 (by norm_num) (by decide)
  have e75 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 75 = 389 :=
    nth_of_count_138 _ 75 389 (by norm_num) (by decide)
  have e76 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 76 = 397 :=
    nth_of_count_138 _ 76 397 (by norm_num) (by decide)
  have e77 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 77 = 401 :=
    nth_of_count_138 _ 77 401 (by norm_num) (by decide)
  have e78 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 78 = 409 :=
    nth_of_count_138 _ 78 409 (by norm_num) (by decide)
  have e79 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 79 = 419 :=
    nth_of_count_138 _ 79 419 (by norm_num) (by decide)
  have e80 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 80 = 421 :=
    nth_of_count_138 _ 80 421 (by norm_num) (by decide)
  have e81 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 81 = 431 :=
    nth_of_count_138 _ 81 431 (by norm_num) (by decide)
  have e82 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 82 = 433 :=
    nth_of_count_138 _ 82 433 (by norm_num) (by decide)
  have e83 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 83 = 439 :=
    nth_of_count_138 _ 83 439 (by norm_num) (by decide)
  have e84 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 84 = 443 :=
    nth_of_count_138 _ 84 443 (by norm_num) (by decide)
  have e85 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 85 = 449 :=
    nth_of_count_138 _ 85 449 (by norm_num) (by decide)
  have e86 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 86 = 457 :=
    nth_of_count_138 _ 86 457 (by norm_num) (by decide)
  have e87 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 87 = 461 :=
    nth_of_count_138 _ 87 461 (by norm_num) (by decide)
  have e88 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 88 = 463 :=
    nth_of_count_138 _ 88 463 (by norm_num) (by decide)
  have e89 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 89 = 467 :=
    nth_of_count_138 _ 89 467 (by norm_num) (by decide)
  have e90 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 90 = 479 :=
    nth_of_count_138 _ 90 479 (by norm_num) (by decide)
  have e91 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 91 = 487 :=
    nth_of_count_138 _ 91 487 (by norm_num) (by decide)
  have e92 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 92 = 491 :=
    nth_of_count_138 _ 92 491 (by norm_num) (by decide)
  have e93 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 93 = 499 :=
    nth_of_count_138 _ 93 499 (by norm_num) (by decide)
  have e94 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 94 = 503 :=
    nth_of_count_138 _ 94 503 (by norm_num) (by decide)
  have e95 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 95 = 509 :=
    nth_of_count_138 _ 95 509 (by norm_num) (by decide)
  have e96 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 96 = 521 :=
    nth_of_count_138 _ 96 521 (by norm_num) (by decide)
  have e97 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 97 = 523 :=
    nth_of_count_138 _ 97 523 (by norm_num) (by decide)
  have e98 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 98 = 541 :=
    nth_of_count_138 _ 98 541 (by norm_num) (by decide)
  have e99 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 99 = 547 :=
    nth_of_count_138 _ 99 547 (by norm_num) (by decide)
  have e100 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 100 = 557 :=
    nth_of_count_138 _ 100 557 (by norm_num) (by decide)
  have e101 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 101 = 563 :=
    nth_of_count_138 _ 101 563 (by norm_num) (by decide)
  have e102 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 102 = 569 :=
    nth_of_count_138 _ 102 569 (by norm_num) (by decide)
  have e103 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 103 = 571 :=
    nth_of_count_138 _ 103 571 (by norm_num) (by decide)
  have e104 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 104 = 577 :=
    nth_of_count_138 _ 104 577 (by norm_num) (by decide)
  have e105 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 105 = 587 :=
    nth_of_count_138 _ 105 587 (by norm_num) (by decide)
  have e106 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 106 = 593 :=
    nth_of_count_138 _ 106 593 (by norm_num) (by decide)
  have e107 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 107 = 599 :=
    nth_of_count_138 _ 107 599 (by norm_num) (by decide)
  have e108 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 108 = 601 :=
    nth_of_count_138 _ 108 601 (by norm_num) (by decide)
  have e109 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 109 = 607 :=
    nth_of_count_138 _ 109 607 (by norm_num) (by decide)
  have e110 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 110 = 613 :=
    nth_of_count_138 _ 110 613 (by norm_num) (by decide)
  have e111 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 111 = 617 :=
    nth_of_count_138 _ 111 617 (by norm_num) (by decide)
  have e112 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 112 = 619 :=
    nth_of_count_138 _ 112 619 (by norm_num) (by decide)
  have e113 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 113 = 631 :=
    nth_of_count_138 _ 113 631 (by norm_num) (by decide)
  have e114 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 114 = 641 :=
    nth_of_count_138 _ 114 641 (by norm_num) (by decide)
  have e115 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 115 = 643 :=
    nth_of_count_138 _ 115 643 (by norm_num) (by decide)
  have e116 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 116 = 647 :=
    nth_of_count_138 _ 116 647 (by norm_num) (by decide)
  have e117 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 117 = 653 :=
    nth_of_count_138 _ 117 653 (by norm_num) (by decide)
  have e118 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 118 = 659 :=
    nth_of_count_138 _ 118 659 (by norm_num) (by decide)
  have e119 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 119 = 661 :=
    nth_of_count_138 _ 119 661 (by norm_num) (by decide)
  have e120 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 120 = 673 :=
    nth_of_count_138 _ 120 673 (by norm_num) (by decide)
  have e121 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 121 = 677 :=
    nth_of_count_138 _ 121 677 (by norm_num) (by decide)
  have e122 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 122 = 683 :=
    nth_of_count_138 _ 122 683 (by norm_num) (by decide)
  have e123 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 123 = 691 :=
    nth_of_count_138 _ 123 691 (by norm_num) (by decide)
  have e124 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 124 = 701 :=
    nth_of_count_138 _ 124 701 (by norm_num) (by decide)
  have e125 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 125 = 709 :=
    nth_of_count_138 _ 125 709 (by norm_num) (by decide)
  have e126 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 126 = 719 :=
    nth_of_count_138 _ 126 719 (by norm_num) (by decide)
  have e127 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 127 = 727 :=
    nth_of_count_138 _ 127 727 (by norm_num) (by decide)
  have e128 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 128 = 733 :=
    nth_of_count_138 _ 128 733 (by norm_num) (by decide)
  have e129 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 129 = 739 :=
    nth_of_count_138 _ 129 739 (by norm_num) (by decide)
  have e130 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 130 = 743 :=
    nth_of_count_138 _ 130 743 (by norm_num) (by decide)
  have e131 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 131 = 751 :=
    nth_of_count_138 _ 131 751 (by norm_num) (by decide)
  have e132 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 132 = 757 :=
    nth_of_count_138 _ 132 757 (by norm_num) (by decide)
  have e133 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 133 = 761 :=
    nth_of_count_138 _ 133 761 (by norm_num) (by decide)
  have e134 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 134 = 769 :=
    nth_of_count_138 _ 134 769 (by norm_num) (by decide)
  have e135 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 135 = 773 :=
    nth_of_count_138 _ 135 773 (by norm_num) (by decide)
  have e136 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 136 = 787 :=
    nth_of_count_138 _ 136 787 (by norm_num) (by decide)
  have e137 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 = 797 :=
    nth_of_count_138 _ 137 797 (by norm_num) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [e137, e136, e135, e134, e133, e132, e131, e130, e129, e128, e127, e126, e125,
      e124, e123, e122, e121, e120, e119, e118, e117, e116, e115, e114, e113, e112,
      e111, e110, e109, e108, e107, e106, e105, e104, e103, e102, e101, e100, e99, e98,
      e97, e96, e95, e94, e93, e92, e91, e90, e89, e88, e87, e86, e85, e84, e83, e82,
      e81, e80, e79, e78, e77, e76, e75, e74, e73, e72, e71, e70, e69, e68, e67, e66,
      e65, e64, e63, e62, e61, e60, e59, e58, e57, e56, e55, e54, e53, e52, e51, e50,
      e49, e48, e47, e46, e45, e44, e43, e42, e41, e40, e39, e38, e37, e36, e35, e34,
      e33, e32, e31, e30, e29, e28, e27, e26, e25, e24, e23, e22, e21, e20, e19, e18,
      e17, e16, e15, e14, e13, e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0]
  norm_num
-- simp.AI include end: sum_inv_odd_prime_range_138_lt

set_option maxRecDepth 400000 in set_option maxHeartbeats 3000000 in
theorem sum_inv_odd_prime_range_199_lt :
    ∑ i ∈ Finset.range 199,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 19 / 10 := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
      = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have h137 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 = 797 := by
    have hc : Nat.count (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 797 = 137 := by decide
    have hm : Nat.Prime 797 ∧ (797 : ℕ) ≠ 2 := by norm_num
    rw [← hc]
    exact Nat.nth_count hm
  have h138 : ∑ i ∈ Finset.range 138,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 5 / 3 := by
    have h := sum_inv_odd_prime_range_138_lt
    have h0 : (0 : ℚ) < 4 / ((3 : ℚ) ^ 78) := by positivity
    linarith
  have htail : ∑ i ∈ Finset.range 61,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) : ℕ) : ℚ)⁻¹
      ≤ 61 / 797 := by
    have hge : ∀ i ∈ Finset.range 61,
        (797 : ℚ) ≤ ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) : ℕ) : ℚ) := by
      intro i hi
      have hi61 : i < 61 := Finset.mem_range.mp hi
      have hle : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137
          ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) :=
        Nat.nth_monotone hinf (by omega)
      rw [h137] at hle
      exact_mod_cast hle
    calc ∑ i ∈ Finset.range 61,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) : ℕ) : ℚ)⁻¹
        ≤ ∑ i ∈ Finset.range 61, (797 : ℚ)⁻¹ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (hge i hi)
      _ = 61 / 797 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have hadd := Finset.sum_range_add (fun i : ℕ =>
    ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 138 61
  have h199 : 138 + 61 = 199 := by norm_num
  rw [h199] at hadd
  have hshift : ∑ x ∈ Finset.range 61,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) : ℕ) : ℚ)⁻¹
      = ∑ i ∈ Finset.range 61,
        ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (i + 138) : ℕ) : ℚ)⁻¹ := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm 138 i]
  rw [hadd, hshift]
  linarith
-- simp.AI include end: sum_inv_odd_prime_range_199_lt
set_option maxRecDepth 400000 in set_option maxHeartbeats 3000000 in
theorem sum_inv_odd_prime_range_513_lt :
    ∑ i ∈ Finset.range 513,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹
      < 2 - 4 / ((3 : ℚ) ^ 16) := by
  have hset : Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)
      = {x : ℕ | Nat.Prime x} \ {2} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_diff, Set.mem_singleton_iff]
  have hinf : (Set.ofPred (fun p : ℕ => Nat.Prime p ∧ p ≠ 2)).Infinite := by
    rw [hset]
    exact Nat.infinite_setOf_prime.diff (Set.finite_singleton 2)
  have h137 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 = 797 :=
    nth_of_count_138 (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137 797 (by norm_num) (by decide)
  have h198 : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 198 = 1223 :=
    nth_of_count_138 (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 198 1223 (by norm_num) (by decide)
  have h138 : ∑ i ∈ Finset.range 138,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹ < 5 / 3 := by
    have h := sum_inv_odd_prime_range_138_lt
    have h0 : (0 : ℚ) < 4 / ((3 : ℚ) ^ 78) := by positivity
    linarith
  have htail1 : ∑ x ∈ Finset.range 61,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) : ℕ) : ℚ)⁻¹
      ≤ 61 / 797 := by
    have hge : ∀ x ∈ Finset.range 61,
        (797 : ℚ) ≤ ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) : ℕ) : ℚ) := by
      intro x hx
      have hle : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 137
          ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) :=
        Nat.nth_monotone hinf (by omega)
      rw [h137] at hle
      exact_mod_cast hle
    calc ∑ x ∈ Finset.range 61,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (138 + x) : ℕ) : ℚ)⁻¹
        ≤ ∑ x ∈ Finset.range 61, (797 : ℚ)⁻¹ := by
          apply Finset.sum_le_sum
          intro x hx
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (hge x hx)
      _ = 61 / 797 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have htail2 : ∑ x ∈ Finset.range 314,
      ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (199 + x) : ℕ) : ℚ)⁻¹
      ≤ 314 / 1223 := by
    have hge : ∀ x ∈ Finset.range 314,
        (1223 : ℚ) ≤ ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (199 + x) : ℕ) : ℚ) := by
      intro x hx
      have hle : Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) 198
          ≤ Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (199 + x) :=
        Nat.nth_monotone hinf (by omega)
      rw [h198] at hle
      exact_mod_cast hle
    calc ∑ x ∈ Finset.range 314,
          ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) (199 + x) : ℕ) : ℚ)⁻¹
        ≤ ∑ x ∈ Finset.range 314, (1223 : ℚ)⁻¹ := by
          apply Finset.sum_le_sum
          intro x hx
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (hge x hx)
      _ = 314 / 1223 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          norm_num
  have h1 := Finset.sum_range_add (fun i : ℕ =>
    ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 138 61
  have h2 := Finset.sum_range_add (fun i : ℕ =>
    ((Nat.nth (fun p : ℕ => Nat.Prime p ∧ p ≠ 2) i : ℕ) : ℚ)⁻¹) 199 314
  have h199 : 138 + 61 = 199 := by norm_num
  have h513 : 199 + 314 = 513 := by norm_num
  rw [h199] at h1
  rw [h513] at h2
  have hnum : (5 / 3 : ℚ) + 61 / 797 + 314 / 1223 < 2 - 4 / ((3 : ℚ) ^ 16) := by norm_num
  rw [h2, h1]
  linarith
