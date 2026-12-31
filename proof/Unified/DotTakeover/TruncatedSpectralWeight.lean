import Unified.DotTakeover.TruncatedSpectralCore
import Unified.Local16.RegBoundsActual
import Unified.Local16.StrongEstimate

/- Physical truncated-start spectral weight. Only the half-drop projection
of the original bridge-descent conclusion is an explicit conditional premise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified CriticalGeometry
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.TruncatedSpectral

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {k γ C c : ℝ}

/-- Direct deterministic-time consequence of the original bridge infimum bound,
not an input about spectral weights. The constants are chosen before starts. -/
def HalfDrop (P : Measure Ω) (X : Paths.Process Ω) (μ : FM) (k γ C c : ℝ) : Prop :=
  ∀ H : ℝ, 0 < H → ∀ T : ℝ≥0, (T:ℝ) < H → ∀ x : ℝ,
    P.real {w | heatRead H k (H-T) x (X T w) ≤ heatRead H k H x μ / 2} ≤
      C * Real.exp (-c*(heatRead H k H x μ)^(1-γ))

theorem short_scale {H R k : ℝ} (hH : 0 < H) (hR : 1 ≤ R) :
    shortLag H R ^ (-k) = (256^k * R^(2*k)) * H^(-k) := by
  unfold shortLag
  rw [Real.div_rpow hH.le (by positivity),Real.rpow_neg (by positivity : 0 ≤ 256*R^2),
    div_inv_eq_mul,Real.mul_rpow (by norm_num) (by positivity : 0 ≤ R^2),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ R)]
  norm_num
  ring

theorem sqrt_square_mean {A : Ω → FM} (ma : Measurable A)
    (iy : Integrable (fun w => heatMoment (A w) 128) P)
    (iz : Integrable (fun w => (1+heatMoment (A w) 1)^(-32:ℝ)) P) :
    Integrable (fun w => wide 128 (A w)) P ∧
    (∫ w, wide 128 (A w) ∂P) ≤ (∫ w, heatMoment (A w) 128 ∂P)^(1/4:ℝ) *
      (∫ w, (1+heatMoment (A w) 1)^(-32:ℝ) ∂P)^(1/4:ℝ) := by
  have mw : Measurable (wide 128) := ((heatMomentMeas (by norm_num : (0:ℝ) < 128)).pow_const _).mul
    (((heatMomentMeas zero_lt_one).const_add 1).pow_const _)
  have h := squareCauchy ma mw (fun ν => ⟨wideNonneg ν 128,le_rfl⟩) iy iz
  have hf : MemLp (fun w => wide 128 (A w)) 2 P :=
    (memLp_two_iff_integrable_sq (mw.comp ma).aestronglyMeasurable).mpr h.1
  have hi : Integrable (fun w => wide 128 (A w)) P := hf.integrable (by norm_num)
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all P fun w => wideNonneg (A w) 128)
    (ae_of_all P fun _ => (zero_le_one : (0:ℝ) ≤ 1))
    (by simpa using hf) (by simpa using (memLp_const (μ:=P) (p:=2) (1:ℝ)))
  simp only [mul_one,Real.rpow_two,one_div,one_pow,Real.one_rpow,integral_const,probReal_univ,one_smul] at hc
  have hn : 0 ≤ ∫ w, wide 128 (A w)^2 ∂P := integral_nonneg fun w => sq_nonneg _
  have hy : 0 ≤ ∫ w, heatMoment (A w) 128 ∂P := integral_nonneg fun w => heatMomentNonneg _ _
  have hz : 0 ≤ ∫ w, (1+heatMoment (A w) 1)^(-32:ℝ) ∂P := integral_nonneg fun w =>
    Real.rpow_nonneg (by linarith [heatMomentNonneg (A w) 1]) _
  have hh := Real.rpow_le_rpow hn h.2 (show 0 ≤ (2:ℝ)⁻¹ by norm_num)
  refine ⟨hi,(hc.trans hh).trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hy,
    ← Real.rpow_mul hz] <;> norm_num

theorem normalized_weight_bound {M B D R k : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hR : 1 ≤ R) (Y I : ℝ) (hy : 0 ≤ Y) (hi : 0 ≤ I)
    (hY : Y ≤ B * R^(2*k) * M) (hI : I ≤ D * (1+M)^(-32:ℝ)) :
    Y^(1/4:ℝ) * I^(1/4:ℝ) ≤ (B^(1/4:ℝ)*D^(1/4:ℝ))*R^(k/2) := by
  refine (mul_le_mul (Real.rpow_le_rpow hy hY (by norm_num))
    (Real.rpow_le_rpow hi hI (by norm_num)) (by positivity) (by positivity)).trans ?_
  have hp : 0 < 1+M := by positivity
  have hm : M^(1/4:ℝ) * (1+M)^(-8:ℝ) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hM (by linarith : M ≤ 1+M) (by norm_num))
      (Real.rpow_nonneg hp.le _)).trans ?_
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  rw [Real.mul_rpow (by positivity) hM,Real.mul_rpow hB (by positivity),Real.mul_rpow hD (by positivity),
    ← Real.rpow_mul (by positivity : 0 ≤ R),← Real.rpow_mul hp.le]
  rw [show (2*k)*(1/4:ℝ) = k/2 by ring,show (-32:ℝ)*(1/4:ℝ) = -8 by norm_num]
  calc
    _ = ((B^(1/4:ℝ)*D^(1/4:ℝ))*R^(k/2)) * (M^(1/4:ℝ)*(1+M)^(-8:ℝ)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hm

/-- Uniform over arbitrary nonnegative finite initial mass, with the original
truncation interval and H' exactly H/(256 R_*²). -/
theorem truncated_weight_from_bridge (hk : 0 ≤ k) (hg : γ < 1) (hC : 0 ≤ C) (hc : 0 < c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 inferInstance} {X : Paths.Process Ω} {μ : FM},
      (∀ᵐ w ∂P, X 0 w = μ) → Adapted F X → backwardHeat P F X → HalfDrop P X μ k γ C c →
      ∀ (H R x : ℝ), 0 < H → 1 ≤ R →
      (∀ᵐ y ∂μ.toMeasure, y ∈ Icc (x-R*Real.sqrt H) (x+R*Real.sqrt H)) →
      ∀ T : ℝ≥0, (T:ℝ) = H-shortLag H R →
      let s := shortLag H R
      let V := fun w => (s^(-k)*HeatStart.evolve (X T w) (128*s) x)^(1/4:ℝ) *
        (1+s^(-k)*HeatStart.evolve (X T w) s x)^(-8:ℝ)
      Integrable V P ∧ (∫ w, V w ∂P) ≤ B * R^(k/2) := by
  obtain ⟨D,hD,hcut⟩ := exp_poly hc (sub_pos.mpr hg)
  let B0 := Real.exp 1 * 256^k
  let B1 := C*D + 2^32
  refine ⟨B0^(1/4:ℝ)*B1^(1/4:ℝ),by positivity,?_⟩
  intro Ω m P inst F X μ ini ad mean br H R x hH hR hsupp T hT s V
  have hs : 0 < s := short_pos hH hR
  have hsH : s ≤ H := (short_le hH hR).le
  let A := fun w => focus s k x (X T w)
  let M := heatRead H k H x μ
  have hm : 0 ≤ M := heatReadPos hH k H x μ
  have ma : Measurable A := (focusMeas s k x).comp (ad.measurable (i:=T))
  have hY (w : Ω) : heatMoment (A w) 128 = s^(-k) * HeatStart.evolve (X T w) (128*s) x := by
    unfold A focus
    rw [rawZoomMean _ k x hs (by norm_num),mul_comm s 128]
  have hZ (w : Ω) : heatMoment (A w) 1 = s^(-k) * HeatStart.evolve (X T w) s x := by
    unfold A focus
    rw [rawZoomMean _ k x hs zero_lt_one,mul_one]
  obtain ⟨iy,e⟩ := deterministicRead ini mean T (show 0 < 128*s by positivity) x
  have iY : Integrable (fun w => heatMoment (A w) 128) P := by
    simp_rw [hY]; exact iy.const_mul _
  have hMY : (∫ w, heatMoment (A w) 128 ∂P) ≤ B0 * R^(2*k) * M := by
    simp_rw [hY]; rw [integral_const_mul,e,show (T:ℝ)+128*s = H+127*shortLag H R by dsimp [s]; linarith]
    refine (mul_le_mul_of_nonneg_left (wide_mean_ratio μ hH hR hsupp) (by positivity)).trans_eq ?_
    rw [short_scale hH hR]; unfold B0 M heatRead; ring
  let U := fun w => heatRead H k s x (X T w)
  have mU : Measurable U := (heatReadMeas hs H k x).comp (ad.measurable (i:=T))
  have mZ : Measurable (fun w => heatMoment (A w) 1) := (heatMomentMeas zero_lt_one).comp ma
  have dom (w : Ω) : U w ≤ heatMoment (A w) 1 := by
    rw [hZ]; unfold U heatRead
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hs hsH (neg_nonpos.mpr hk))
      (HeatStart.nonneg _ _ _)
  have tail : P.real {w | U w ≤ M/2} ≤ C*D*(1+M)^(-32:ℝ) := by
    have he := br H hH T (by linarith) x
    have hst : H-(T:ℝ) = s := by linarith
    rw [hst] at he
    exact he.trans ((mul_le_mul_of_nonneg_left (hcut M hm) hC).trans_eq (by ring))
  obtain ⟨iZ,hMZ⟩ := inverse_bound hm (mul_nonneg hC (by linarith)) mU mZ
    (fun w => heatMomentNonneg _ _) dom tail
  obtain ⟨iV, hV⟩ := sqrt_square_mean ma iY iZ
  have eq (w : Ω) : wide 128 (A w) = V w := by
    change (heatMoment (A w) 128)^(1/4:ℝ) * (1+heatMoment (A w) 1)^(-8:ℝ) = _
    rw [hY,hZ]
  simp_rw [eq] at iV hV
  exact ⟨iV,hV.trans (normalized_weight_bound hm (by positivity) (by positivity) hR _ _
    (integral_nonneg fun w => heatMomentNonneg _ _) (integral_nonneg fun w => Real.rpow_nonneg (by linarith [heatMomentNonneg (A w) 1]) _)
    hMY hMZ)⟩

/-- Actual power weak equation on the original filtration supplies every mean
and initial input, without an added mass bound. The remaining explicit
condition is exactly the original bridge-descent half-drop projection. -/
theorem truncated_start_spectral_weight {a γ : ℝ} (ha : Local16.RootAux.Admissible a γ)
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    let k := SHEClosed.Joint.scaling a γ
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 inferInstance} [F.IsComplete P] [F.IsRightContinuous]
      {d : Local16.ClockRoot.Driver P F a} {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FM},
      Local16.SchemePath d .power γ μ X u → HalfDrop P X μ k γ C c →
      ∀ (H R x : ℝ), 0 < H → 1 ≤ R →
      (∀ᵐ y ∂μ.toMeasure, y ∈ Icc (x-R*Real.sqrt H) (x+R*Real.sqrt H)) →
      ∀ T : ℝ≥0, (T:ℝ) = H-shortLag H R →
      let s := shortLag H R
      let V := fun w => (s^(-k)*HeatStart.evolve (X T w) (128*s) x)^(1/4:ℝ) *
        (1+s^(-k)*HeatStart.evolve (X T w) s x)^(-8:ℝ)
      Integrable V P ∧ (∫ w, V w ∂P) ≤ B * R^(k/2) := by
  intro k
  obtain ⟨B,hB,h⟩ := truncated_weight_from_bridge (k:=k) (γ:=γ)
    (scalingPositive ha.lower ha.upper ha.sub) ha.sub hC hc
  refine ⟨B,hB,?_⟩
  intro Ω m P inst F fc fr d X u μ p br H R x hH hR hsupp T hT
  have hd := (Local16.Strong.path_equation p).2.1
  have hb := (Local16.regularized_bounds p (B:=μ.mass) le_rfl).1.heat.projection
  exact h P hd.initial hd.adapted hb br H R x hH hR hsupp T hT

end Unified.DotTakeover.TruncatedSpectral
#check @Unified.DotTakeover.TruncatedSpectral.truncated_start_spectral_weight
#print axioms Unified.DotTakeover.TruncatedSpectral.truncated_start_spectral_weight
