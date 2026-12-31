import G19RotApprox
import G19RotGrid
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
open Unified.Gaussian.WalshExp Theory05.Levy
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W B : WhiteNoise P F}
    {s t : ℝ≥0} {n : ℕ}

variable {H K : Scalar Ω}

theorem rot_ae_limit {X v : Ω → ℝ} {r : ℕ → GridRep P F} (h : RotApprox W X v r)
    {L : ℝ} (hL : ∀ᵐ w ∂P, v w < L) :
    ∀ᵐ w ∂P, Tendsto (fun n => rotRoll W (r n).grid (r n).data L Finset.univ w) atTop
      (𝓝 (rotPhi (X w) (v w))) := by
  filter_upwards [h,hL] with w hw hw'
  have h' := (rotPhi_cont.tendsto (X w,v w)).comp (hw.1.prodMk_nhds hw.2)
  refine h'.congr' ?_
  filter_upwards [hw.2.eventually (gt_mem_nhds hw')] with n hn
  exact (rotRoll_full _ _ L W w hn.le).symm

theorem rot_pair_base (p : whitePair W B) (ph : PredictableField F H)
    (lh : MemLp (zeroExtendField H) 2 (Gaussian.WalshExp.full P))
    (pk : PredictableField F K) (lk : MemLp (zeroExtendField K) 2 (Gaussian.WalshExp.full P))
    {L : ℝ} (hl : 0 ≤ L) (hb : ∀ᵐ w ∂P,
      pathSq (zeroExtendField H) w < L ∧ pathSq (zeroExtendField K) w < L) :
    (∫ w, rotPhi (predictableIntegral W ph lh w) (pathSq (zeroExtendField H) w) *
      rotPhi (predictableIntegral B pk lk w) (pathSq (zeroExtendField K) w) ∂P) = 1 := by
  obtain ⟨d,G,a,b,ha,hb'⟩ := rot_joint_sequences W B ph lh pk lk
  let g := fun (n : ℕ) (w : Ω) =>
    rotRoll W (G n) (a n) L Finset.univ w * rotRoll B (G n) (b n) L Finset.univ w
  have ht := tendsto_integral_of_dominated_convergence (μ:=P) (F:=g)
    (f:=fun w => rotPhi (predictableIntegral W ph lh w) (pathSq (zeroExtendField H) w) *
      rotPhi (predictableIntegral B pk lk w) (pathSq (zeroExtendField K) w))
    (fun _ => Real.exp (L/2)*Real.exp (L/2))
    (fun n => ((rotRoll_global (G n) (a n) L W _).mul
      (rotRoll_global (G n) (b n) L B _)).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun w => by
      unfold g
      rw [norm_mul]
      exact mul_le_mul (rotRoll_bound _ _ L W hl _ w) (rotRoll_bound _ _ L B hl _ w)
        (norm_nonneg _) (Real.exp_pos _).le)
    ((rot_ae_limit ha (hb.mono fun _ hh => hh.1)).and
      (rot_ae_limit hb' (hb.mono fun _ hh => hh.2)) |>.mono fun _ h => h.1.mul h.2)
  refine tendsto_nhds_unique ht ?_
  exact tendsto_const_nhds.congr (fun n => (rot_grid _ _ _ L p hl Finset.univ).symm)

theorem rot_phase (p : whitePair W B) (ph : PredictableField F H)
    (lh : MemLp (zeroExtendField H) 2 (Gaussian.WalshExp.full P))
    (pk : PredictableField F K) (lk : MemLp (zeroExtendField K) 2 (Gaussian.WalshExp.full P))
    {c : ℝ} (hc : ∀ᵐ w ∂P, pathSq (zeroExtendField H) w + pathSq (zeroExtendField K) w = c) :
    (∫ w, phase (predictableIntegral W ph lh w + predictableIntegral B pk lk w) ∂P) =
      normal c := by
  have hL : 0 ≤ |c| + 1 := by positivity
  have ht (A : Scalar Ω) (w : Ω) : 0 ≤ pathSq (zeroExtendField A) w :=
    integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have he := rot_pair_base p ph lh pk lk hL (hc.mono fun w hw => by
    constructor <;> linarith [ht H w,ht K w,le_abs_self c])
  rw [← one_mul (normal c),← he,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hc] with w hw
  rw [← rotPhi_mul,hw,rotPhi,mul_assoc,← normal_add,neg_add_cancel]
  simp [normal]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.rot_ae_limit
#print axioms SHEUnified.Group19.Triangle.rot_ae_limit
#check @SHEUnified.Group19.Triangle.rot_pair_base
#print axioms SHEUnified.Group19.Triangle.rot_pair_base
#check @SHEUnified.Group19.Triangle.rot_phase
#print axioms SHEUnified.Group19.Triangle.rot_phase

