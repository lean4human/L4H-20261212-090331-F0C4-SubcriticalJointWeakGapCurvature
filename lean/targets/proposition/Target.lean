import Mathlib

open Set Filter Topology

noncomputable def subcriticalNormalizedCost
    (α β γ c : ℝ) (z : ℝ × ℝ) : ℝ :=
  let u := z.1
  let v := z.2
  let p := 1 - c * u
  let q := 1 - c * v
  let s := 2 - c * u - c * v
  α * ((q ^ 2 + 3) / (2 * u ^ 2 * v * s) +
    (p ^ 2 + p * q + q ^ 2 - p - q + 3) / (2 * u * v ^ 2 * s)) +
  β * ((q ^ 2 + 3) / (u ^ 2 * (2 - c * u) * (v - u) * s)) +
  γ * ((p ^ 2 + 3) / (v ^ 2 * (2 - c * v) * (v - u) * s))

def subcriticalCappedUnitDirections : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | (0 < p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 ≤ 1) ∧ p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

noncomputable def subcriticalOptimalCurvature (β γ c : ℝ) : ℝ :=
  sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    iteratedDeriv 2 (fun r : ℝ => subcriticalNormalizedCost 1 β γ c (r • p.2 + p.1)) 0)
    '' subcriticalCappedUnitDirections)

def subcriticalRadialNumerator (c : ℝ) : ℝ :=
  40 - 76 * c + 53 * c ^ 2 - 24 * c ^ 3

noncomputable def subcriticalDiagonalCurvature (c m : ℝ) : ℝ :=
  (8 - 7 * c * m + 6 * (c * m) ^ 2) / (2 * (1 - c * m) * m ^ 5)

noncomputable def subcriticalLeadingGap (c m : ℝ) : ℝ :=
  ((c * m) ^ 2 - 2 * c * m + 4) / (4 * m ^ 2 * (2 - c * m) * (1 - c * m))

noncomputable def subcriticalLimitSlope (rho : ℝ) : ℝ :=
  rho * (76 - 106 * rho + 72 * rho ^ 2) / (2 * (1 - rho) ^ 2)

def SubcriticalJointWeakGapClaim : Prop :=
  ∀ (rho : ℝ), rho ∈ Ioo 0 1 → subcriticalRadialNumerator rho = 0 →
  ∀ (cap : ℝ → ℝ), Tendsto cap (𝓝[>] 0) (𝓝 rho) →
    (∀ᶠ e in 𝓝[>] 0, cap e ∈ Ioo 0 rho) →
  ∀ (share : ℝ → ℝ), (∀ᶠ e in 𝓝[>] 0, share e ∈ Icc 0 1) →
  let delta (e : ℝ) := rho / cap e - 1
  Tendsto (fun e => e / (delta e) ^ 5) (𝓝[>] 0) (𝓝 0) →
  let A := subcriticalLimitSlope rho
  let b := subcriticalLeadingGap rho 1
  let k := (3 * b / A) ^ ((4 : ℝ)⁻¹)
  let L := (4 / 3) * A * k
  Tendsto (fun e => (subcriticalOptimalCurvature (e * share e) (e * (1 - share e)) (cap e) -
    subcriticalDiagonalCurvature (cap e) 1) / ((delta e) ^ (3 / 4 : ℝ) * e ^ (1 / 4 : ℝ)))
    (𝓝[>] 0) (𝓝 L) ∧
  0 < k ∧ A * k + b / k ^ 3 = L ∧ ∀ y : ℝ, 0 < y → L ≤ A * y + b / y ^ 3

def wishpool_target_prop : Prop := SubcriticalJointWeakGapClaim
