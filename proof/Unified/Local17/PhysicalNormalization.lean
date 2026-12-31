import Unified.Local17.PhysicalAverage

/-! All positive scales, with the paper's normalization sup F/V = 1. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

variable {K : Law} {k b θ ρ C : ℝ} {F : State → ℝ}

theorem positive_state {A : FM → ℝ} (pos : positiveBoxes A) (μ : State) : 0 < A μ.val := by
  let L := max (Y μ) (Z μ)⁻¹
  have lp := (yp μ).trans_le (le_max_left (Y μ) (Z μ)⁻¹)
  obtain ⟨a,ha,low⟩ := pos L lp
  have h : L⁻¹ ≤ Z μ := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr (zp μ))
      (le_max_right (Y μ) (Z μ)⁻¹)
  exact ha.trans_le (low μ.val ⟨h,le_max_left _ _⟩)

theorem normalize_full {A : FM → ℝ} (pos : positiveBoxes A) (m : Measurable A)
    (bd : ∀ μ, 0 ≤ A μ ∧ A μ ≤ C * restoreZero 0 V μ)
    (e : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, act (full K k s) A μ = s ^ ρ * A μ) :
    ∃ H : FM → ℝ, Measurable H ∧ H 0 = 0 ∧ (∀ μ, 0 ≤ H μ) ∧
      HasWeightedNorm V (fun μ => H μ.val) 1 ∧ positiveBoxes H ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s H μ = s ^ ρ * H μ := by
  let a := fun μ : State => A μ.val
  let D := weightedNorm V a
  have hv : ∀ μ, 0 < V μ := weight_pos yp zn (1/4) 8
  have ub (μ : State) : |a μ| ≤ C * V μ := by
    rw [abs_of_nonneg (bd μ.val).1, ← restoreZero_val V μ]
    exact (bd μ.val).2
  let _ : Nonempty State := inhabited_state
  have hn : HasWeightedNorm V a D :=
    isLUB_ciSup (show BddAbove (range fun x => |a x| / V x) from by
      refine ⟨C,?_⟩
      rintro _ ⟨x,rfl⟩
      exact (div_le_iff₀ (hv x)).mpr (ub x))
  obtain ⟨μ⟩ := inhabited_state
  have dp : 0 < D := pos_of_mul_pos_left
    ((abs_pos.mpr (positive_state pos μ).ne').trans_le (hn.bound hv μ)) (hv μ).le
  have az : A 0 = 0 := by
    have t := (bd 0).2
    rw [restoreZero_zero, mul_zero] at t
    exact le_antisymm t (bd 0).1
  refine ⟨fun μ => A μ / D,m.div_const D,by simp [az],fun x => div_nonneg (bd x).1 dp.le,
    hn.normalize_one dp,?_,?_⟩
  · intro L hl
    obtain ⟨c,hc,low⟩ := pos L hl
    exact ⟨c/D,div_pos hc dp,fun x hx => div_le_div_of_nonneg_right (low x hx) dp.le⟩
  · intro s hs x
    rw [← full_read (m.div_const D), act, integral_div, ← mul_div_assoc, ← e s hs]
    rfl

theorem physical_normalization (hb : b ∈ Ioo (0:ℝ) 1) (hr : 0 ≤ ρ)
    (lim : discreteLimit K k b (b ^ ρ) θ F) (pos : positiveBoxes (restoreZero 0 F))
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ) (hit : shortHits K k b)
    (sem : scaleLaw K k) (hc : 0 ≤ C)
    (joint : Measurable (fun p : ℝ × FM =>
      act (full K k (Real.exp (-max p.1 0))) (restoreZero 0 F) p.2))
    (bound : ∀ s ∈ Icc b 1, ∀ μ, act (full K k s) (restoreZero 0 F) μ ≤ C * restoreZero 0 V μ) :
    ∃ H : FM → ℝ, Measurable H ∧ H 0 = 0 ∧ (∀ μ, 0 ≤ H μ) ∧
      HasWeightedNorm V (fun μ => H μ.val) 1 ∧ positiveBoxes H ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, readQ K focus k s H μ = s ^ ρ * H μ := by
  have ap := average_pos hb hr lim pos law hit joint bound
  have comp := full_comp lim sem law
  have nn := full_pos lim
  obtain ⟨_,_,_,_,_,_,mf,_,e⟩ := lim
  have eig (μ) : act (full K k b) (restoreZero 0 F) μ = b ^ ρ * restoreZero 0 F μ :=
    (full_read mf _ _).trans (e μ)
  obtain ⟨ma,⟨_,_,bd⟩,rel⟩ := zoom_period_averaging hb hc nn
    (fun s hs μ => (full_mass k μ (law s hs μ)).le) joint comp eig bound
  exact normalize_full ap ma bd rel

end Unified.Local17.Physical
