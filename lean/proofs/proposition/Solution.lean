-- trureturing-ref: 9cefd19ed60c59d6bd0a4831acdfc702c167234b
import Target
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap

theorem wishpool_solution : wishpool_target_prop := by
  intro rho hRho hRoot cap hc hCap share hShare delta hSmall A b k L
  have hSub : ∀ᶠ e in 𝓝[>] (0 : ℝ), cap e < rho :=
    hCap.mono fun _ h => h.2
  constructor
  · exact subcritical_joint_weak_gap_asymptotic
      (rho := rho) hRoot (cap := cap) hc hSub (share := share) hShare hSmall
  · have hRhoPos : 0 < rho := hRho.1
    have hOne : 0 < 1 - rho := sub_pos.mpr hRho.2
    have hTwo : 0 < 2 - rho := by linarith only [hOne]
    have hA : 0 < A := by
      have hn : 0 < 76 - 106 * rho + 72 * rho ^ 2 := by
        nlinarith only [sq_nonneg (rho - 53 / 72)]
      exact div_pos (mul_pos hRhoPos hn) (mul_pos (by norm_num) (pow_pos hOne 2))
    have hb : 0 < b := by
      have hn : 0 < rho ^ 2 - 2 * rho + 4 := by
        nlinarith only [sq_nonneg (rho - 1)]
      simpa only [b, subcriticalLeadingGap, mul_one, one_pow] using
        div_pos hn (show 0 < (4 : ℝ) * (2 - rho) * (1 - rho) by positivity)
    have hRatio : 0 < 3 * b / A := by positivity
    have hk : 0 < k := Real.rpow_pos_of_pos hRatio _
    have hk4 : k ^ 4 = 3 * b / A :=
      Real.rpow_inv_natCast_pow hRatio.le (by decide : (4 : ℕ) ≠ 0)
    have hBalance : 3 * b = A * k ^ 4 := by
      rw [hk4, ← mul_div_assoc, mul_comm A, mul_div_cancel_right₀ _ hA.ne']
    have hAttains : A * k + b / k ^ 3 = L := by
      dsimp only [L]
      field_simp [hk.ne']
      linear_combination hBalance
    refine ⟨hk, hAttains, ?_⟩
    intro y hyPos
    have hGap : A * y + b / y ^ 3 - L =
        A * (y - k) ^ 2 * (3 * y ^ 2 + 2 * k * y + k ^ 2) / (3 * y ^ 3) := by
      have hbEq : b = A * k ^ 4 / 3 :=
        (eq_div_iff (by norm_num : (3 : ℝ) ≠ 0)).2 (by linarith only [hBalance])
      dsimp only [L]
      rw [hbEq]
      field_simp [hyPos.ne'] <;> ring
    exact sub_nonneg.mp (by
      rw [hGap]
      positivity)
