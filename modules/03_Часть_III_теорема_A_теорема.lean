/-! ## Часть III: теорема A (ω-теорема) -/

theorem omega_theorem {n : ℕ} (v x k : Fin n → ZMod 2) :
    gfun v (x + k) * (starRingEnd ℂ) (gfun v x)
      = omegaC ^ (natdot v k % 8) * (starRingEnd ℂ) (omegaC ^ (2 * natdot3 v x k % 8)) := by
  have hs := natdot_shift v x k
  unfold gfun
  rw [conj_omega_pow, ← pow_add, conj_omega_pow, ← pow_add]
  refine omega_congr ?_
  omega

