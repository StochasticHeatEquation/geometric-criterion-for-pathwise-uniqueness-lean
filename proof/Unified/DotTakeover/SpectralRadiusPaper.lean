import Unified.DotTakeover.SpectralRadius

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
noncomputable section
namespace Unified.Local17

def paperHit {Ω : Type*} (S : Ω → Set ℝ) (I : Set ℝ) : Set Ω :=
  {ω | (S ω ∩ I).Nonempty}

theorem spectral_radius_hit_paper {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {z : E} [Nonempty {x : E // x ≠ z}]
    (_hz : MeasurableSet ({z} : Set E)) (P : Kernel E E)
    (_subMarkov : ∀ x, P x Set.univ ≤ 1) (V : E → ℝ)
    (mv : Measurable V) (vz : V z = 0) (hv : ∀ x, x ≠ z → 0 < V x)
    {C D b : ℝ} (hc : 0 ≤ C) (hb : b ∈ Ioo (0 : ℝ) 1)
    (pv : ∀ x, (∫⁻ y, ENNReal.ofReal (V y) ∂P x) ≤ ENNReal.ofReal (C * V x))
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Ω → Set ℝ}
    (pos : 0 < μ.real (paperHit S (Icc (-1) 1)))
    {N : ℕ → ℕ} {I : ∀ n, Fin (N n) → Set ℝ}
    (_intervals : ∀ n i, ∃ c : ℝ, I n i = Ioo (c - b ^ ((n : ℝ) / 2))
      (c + b ^ ((n : ℝ) / 2)) ∨ I n i = Icc (c - b ^ ((n : ℝ) / 2)) (c + b ^ ((n : ℝ) / 2)))
    (cover : ∀ n, Icc (-1 : ℝ) 1 ⊆ ⋃ i, I n i)
    (num : ∀ n, (N n : ℝ) ≤ C * b ^ (-(n : ℝ) / 2))
    {x : ∀ n, Fin (N n) → E}
    (events : ∀ n i, μ.real (paperHit S (I n i)) ≤ C * (act P)^[n] V (x n i))
    (weights : ∀ n i, V (x n i) ≤ D) :
    ∃ r : ℝ,
      Tendsto (fun n : ℕ => nonzeroNorm z V ((act P)^[n] V) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r) ∧
      b ^ (1/2 : ℝ) ≤ r := by
  refine ⟨nonzeroRadius P z V, nonzeroRadius_tendsto mv vz hv hc pv, ?_⟩
  refine radius_hit (K := C) (A := fun n i => paperHit S (I n i)) (x := x) mv vz hv hb pv pos ?_ ?_ events weights
  · intro n ω hw
    obtain ⟨y, hyS, hyI⟩ := hw
    obtain ⟨i, hi⟩ := mem_iUnion.mp (cover n hyI)
    exact mem_iUnion.mpr ⟨i, y, hyS, hi⟩
  · intro n
    have hpow : b ^ (-(n : ℝ) / 2) = (b ^ (1/2 : ℝ))⁻¹ ^ n := by
      rw [show -(n : ℝ) / 2 = - ((1/2 : ℝ) * (n : ℝ)) by ring, Real.rpow_neg hb.1.le,
        Real.rpow_mul_natCast hb.1.le, inv_pow]
    simpa only [hpow] using num n

end Unified.Local17
#check Unified.Local17.spectral_radius_hit_paper
#print axioms Unified.Local17.spectral_radius_hit_paper
