import ShortRatio

/- The short-ratio second moment for every dominated observable. Cauchy
and the inverse estimate use different heat probes of the same solution. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  SHEClosed.Actual SHEClosed.Joint TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}
    {h s k γ C : ℝ} {n : ℕ} {T : ℝ≥0} {Φ : FM → ℝ}

noncomputable def squarePrice (k C : ℝ) (n : ℕ) :=
  (4*2^k)^((1:ℝ)/2)*(inversePrice C n)^((1:ℝ)/2)

theorem wideSquare (ν : FM) :
    wide 128 ν ^ 2 = (heatMoment ν 128)^(1/2:ℝ) * (1+heatMoment ν 1)^(-16:ℝ) := by
  change (heatMoment ν 128 ^ (1/4:ℝ) * (1+heatMoment ν 1)^(-8:ℝ)) ^ 2 = _
  rw [mul_pow,← Real.rpow_mul_natCast (heatMomentNonneg _ _),
    ← Real.rpow_mul_natCast (add_nonneg zero_le_one (heatMomentNonneg _ _))]
  norm_num

theorem squareCauchy {A : Ω → FM} (ma : Measurable A) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (i : Integrable (fun w => heatMoment (A w) 128) P)
    (j : Integrable (fun w => (1+heatMoment (A w) 1)^(-32:ℝ)) P) :
    Integrable (fun w => Φ (A w)^2) P ∧
    (∫ w, Φ (A w)^2 ∂P) ≤ (∫ w, heatMoment (A w) 128 ∂P)^(1/2:ℝ) *
      (∫ w, (1+heatMoment (A w) 1)^(-32:ℝ) ∂P)^(1/2:ℝ) := by
  let f (w : Ω) := (heatMoment (A w) 128)^(1/2:ℝ)
  let g (w : Ω) := (1+heatMoment (A w) 1)^(-16:ℝ)
  have mf : Measurable f := ((heatMomentMeas (by norm_num : (0:ℝ) < 128)).comp ma).pow_const _
  have mg : Measurable g := (((heatMomentMeas zero_lt_one).comp ma).const_add _).pow_const _
  have pf (w) : 0 ≤ f w := Real.rpow_nonneg (heatMomentNonneg _ _) _
  have pg (w) : 0 ≤ g w := Real.rpow_nonneg (add_nonneg zero_le_one (heatMomentNonneg _ _)) _
  have ef (w) : f w ^ 2 = heatMoment (A w) 128 := by
    unfold f
    rw [← Real.rpow_mul_natCast (heatMomentNonneg _ _)]
    norm_num
  have eg (w) : g w ^ 2 = (1+heatMoment (A w) 1)^(-32:ℝ) := by
    unfold g
    rw [← Real.rpow_mul_natCast (add_nonneg zero_le_one (heatMomentNonneg _ _))]
    norm_num
  have lf : MemLp f 2 P := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr
    (by simp_rw [ef]; exact i)
  have lg : MemLp g 2 P := (memLp_two_iff_integrable_sq mg.aestronglyMeasurable).mpr
    (by simp_rw [eg]; exact j)
  have p : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have mul := lf.integrable_mul lg
  have cmp (w) : Φ (A w)^2 ≤ (f*g) w :=
    (pow_le_pow_left₀ (dom (A w)).1 (dom (A w)).2 2).trans_eq (wideSquare _)
  have iΦ : Integrable (fun w => Φ (A w)^2) P := mul.mono'
    ((mΦ.comp ma).pow_const (2:ℕ)).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact cmp w)
  refine ⟨iΦ,(integral_mono iΦ mul cmp).trans ?_⟩
  have c := integral_mul_le_Lp_mul_Lq_of_nonneg p (show 0 ≤ᵐ[P] f from ae_of_all _ pf)
    (show 0 ≤ᵐ[P] g from ae_of_all _ pg) (by simpa using lf) (by simpa using lg)
  simp_rw [Real.rpow_two,ef,eg] at c
  exact c

variable [IsProbabilityMeasure P]

theorem shortSquare (ini : ∀ᵐ w ∂P, X 0 w = μ)
    (ad : Adapted F X) (mean : backwardHeat P F X) (tr : devTransition P F X k γ C)
    (hc : 0 ≤ C) (hg : 0 ≤ γ) (hk : 0 ≤ k) (hn : (32:ℝ) ≤ (n:ℝ)*(1-γ))
    (hh : 0 < h) (hs : s ∈ Icc (h/2) h) (he : s + (T:ℝ) = h) (x : ℝ)
    (ht : heatTrace P F μ X h k x T) (mΦ : Measurable Φ)
    (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν) :
    Integrable (fun w => Φ (focus s k x (X T w))^2) P ∧
    (∫ w, Φ (focus s k x (X T w))^2 ∂P) ≤ squarePrice k C n * wide 128 (focus h k x μ)^2 := by
  obtain ⟨i,b⟩ := shortMean ini mean hk hh hs he x
  obtain ⟨j,d⟩ := shortInverse ini ad mean tr hc hg hk hn hh hs he x ht
  obtain ⟨iΦ,c⟩ := squareCauchy ((focusMeas s k x).comp (ad.measurable (i:=T))) mΦ dom i j
  have a := Real.rpow_le_rpow (integral_nonneg fun _ => heatMomentNonneg _ _) b
    (by norm_num : (0:ℝ) ≤ 1/2)
  have q := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg
    (add_nonneg zero_le_one (heatMomentNonneg _ _)) _) d (by norm_num : (0:ℝ) ≤ 1/2)
  have f := heatMomentNonneg (focus h k x μ) 128
  have g := heatMomentNonneg (focus h k x μ) 1
  have ip : 0 ≤ inversePrice C n := by unfold inversePrice; positivity
  refine ⟨iΦ,c.trans ((mul_le_mul a q (Real.rpow_nonneg (integral_nonneg fun _ =>
    Real.rpow_nonneg (add_nonneg zero_le_one (heatMomentNonneg _ _)) _) _) (by positivity)).trans_eq ?_)⟩
  rw [wideSquare,squarePrice,Real.mul_rpow (by positivity) f,
    Real.mul_rpow ip (by positivity),← Real.rpow_mul (add_nonneg zero_le_one g),
    show (-32:ℝ)*(1/2) = -16 by norm_num]
  ring

end CriticalGeometry
