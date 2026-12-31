import Unified.VisitPair.Ordinary

/- Two original-driver conclusions at a fixed regularization. The incoming
inequalities use exactly one cut test and one half test after cut selection. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Real
open scoped NNReal ENNReal
namespace Unified.VisitPair
open Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X Y : Paths.Process Ω} {s : ℝ≥0}
    {z a A E L H R ε K δ e : ℝ}

def shortRequest (P : Measure Ω) (X Y : Paths.Process Ω) (s : ℝ≥0)
    (f : State → ℝ) (L a z δ : ℝ) : Prop :=
  inc P X Y s f ≤ lap P Y s f * (L*(s:ℝ)^(-a)*z + δ)

theorem short_use (p : Pair P F X Y z) (hz : 0 ≤ z)
    (hl : 0 ≤ L) (ha : 0 ≤ a) (hd : 0 ≤ δ) (hs : 1 ≤ s)
    {f : State → ℝ} (mf : Measurable f) (hf : ∀ μ, 0 ≤ f μ)
    (h : shortRequest P X Y s f L a z δ) :
    inc P X Y s f ≤ L*z + δ := by
  have hv : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos hv (neg_nonpos.mpr ha)
  have h₁ := short_bound p s mf hf (L:=L*(s:ℝ)^(-a)) (δ:=δ)
    (by positivity) h
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hl hpow) hz) le_rfl)

def firstError (c δ : ℝ) := exp 1*c*δ
def secondError (K η e δ : ℝ) := η*(e + 2*exp (-K)*δ)
def supported (ν : State) := ν.toMeasure (Icc (-1) 1)ᶜ = 0

omit [IsProbabilityMeasure P] in
theorem observations_vanish (heq : ∀ᵐ ω ∂P, ∀ v, X v ω = Y v ω)
    (s : ℝ≥0) (B : Set ℝ) (G : Set Ω) : (∫ ω in G, Z X Y s B ω ∂P) = 0 := by
  have h : Z X Y s B =ᵐ[P.restrict G] fun _ => 0 := by
    filter_upwards [ae_restrict_of_ae heq] with ω hw
    simp [Z,diff,hw s]
  rw [integral_congr_ae h,integral_zero]

variable [F.IsComplete P] [F.IsRightContinuous]
    {α γ C₂ η : ℝ} {μ ν : State} {u v : Paths.Field Ω}
    {d : ClockRoot.Driver P F α} {b : Strong.Fixed α}

/-- L30's modified lower bound is used only at k.ε. Its lower constant A
is fixed before k. The uniform short error δ is for the single test 1_D/k.c. -/
theorem first_same_input (x : SchemePath d b.scheme γ (μ+ν) X u)
    (y : SchemePath d b.scheme γ μ Y v)
    (hH : 32 ≤ H) (ha : 0 ≤ a) (hl : 0 ≤ L) (hd : 0 ≤ δ)
    (k : FirstCut A E (heatKernel H 0) L)
    (hm : heat (2*H+4) 0 μ ≤ C₂) (hs : supported ν) (hz : total ν ≤ 1)
    (modified : heat (2*H+4) 0 μ ≤ C₂ → supported ν → total ν ≤ 1 → 0 < total ν →
      ∀ ε ∈ Icc (0:ℝ) E, A * total ν ≤ inc P X Y 1 (firstTest H ε))
    (short : 0 < total ν → shortRequest P X Y 1 (cutTest k.c) L a (total ν) δ) :
    k.c*total ν - firstError k.c δ ≤ firstObs P X Y H k.U k.c := by
  have p := pair_of_paths (b:=b) x y
  have hn : 0 ≤ total ν := measureReal_nonneg
  rcases hn.eq_or_lt with h|h
  · have h₀ := identical_zero (b:=b) x y h.symm
    unfold firstObs firstError
    rw [observations_vanish h₀, ← h, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (mul_pos (exp_pos _) k.low).le hd)
  refine first_obs p hn (by linarith) k (modified hm hs hz h k.ε ⟨k.pos.le,k.small⟩) ?_
  exact short_use (f:=cutTest k.c) p hn hl ha hd le_rfl ((meas_mass unit_meas).div_const _)
    (fun _ => div_nonneg measureReal_nonneg k.low.le) (short h)

/-- L11 supplies R, ε and A before selecting K from A,L.  Here s and η
are arbitrary in the closed time range and half-open height range. -/
theorem second_same_input (x : SchemePath d b.scheme γ (μ+ν) X u)
    (y : SchemePath d b.scheme γ μ Y v)
    {C : ℝ} (hm : heat H 0 μ ≤ C) (hs : supported ν) (hz : total ν ≤ 1)
    (hv : s ∈ Icc (1:ℝ≥0) 2) (ht : η ∈ Ioc (0:ℝ) 1)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hd : 0 ≤ δ) (he : 0 ≤ e)
    (hr : 8 ≤ R) (hε : 0 < ε) (hk : 0 < K) (hcut : 2*exp (-K)*L ≤ A/2)
    (loc : heat H 0 μ ≤ C → supported ν → total ν ≤ 1 → 0 < total ν →
      s ∈ Icc (1:ℝ≥0) 2 → η ∈ Ioc (0:ℝ) 1 →
      A*total ν - e ≤ localized P X Y s R ε η)
    (short : 0 < total ν → shortRequest P X Y s (halfTest R ε η) L a (total ν) δ) :
    A/2*η*total ν - secondError K η e δ ≤ secondObs P X Y s R (2*K+2*K/ε) η := by
  have p := pair_of_paths (b:=b) x y
  have hn : 0 ≤ total ν := measureReal_nonneg
  rcases hn.eq_or_lt with h|h
  · have h₀ := identical_zero (b:=b) x y h.symm
    unfold secondObs secondError
    rw [observations_vanish h₀, ← h, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg ht.1.le (by positivity))
  refine second_obs p hn s hr hε ht.1 hk hcut (loc hm hs hz h hv ht) ?_
  have mf : Measurable (halfTest R ε η) :=
    (((meas_mass (wide_meas R)).div_const η).add ((meas_heat 2 0).const_mul ε)).div_const _
  exact short_use p hn hl ha hd hv.1 mf (fun μ => div_nonneg
    (add_nonneg (div_nonneg measureReal_nonneg ht.1.le)
      (mul_nonneg hε.le (HeatStart.nonneg μ 2 0))) (by norm_num)) (short h)

end Unified.VisitPair
