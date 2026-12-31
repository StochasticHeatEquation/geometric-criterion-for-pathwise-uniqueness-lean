import L13Smooth
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/- Explicit Bochner coefficients and projected rows. The representatives
   used at every spatial point are the smooth representatives, never
   point values chosen from an L² equivalence class. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
namespace OrderChain.Rows
open OrderChain.Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (R : Frame) {G K : ℝ → E}

def coeff (G : ℝ → E) (i : Fin R.width) : E := ∫ z, R.e i z • G z

def row (G : ℝ → E) (y : ℝ) : E := ∑ i, R.e i y • coeff R G i

lemma integrable (h : MemLp G 2 volume) (i : Fin R.width) :
    Integrable (fun z => R.e i z • G z) volume :=
  memLp_one_iff_integrable.mp ((R.mem i).smul (r:=1) h)

lemma mem (G : ℝ → E) : MemLp (row R G) 2 volume := by
  exact memLp_finsetSum (f:=fun i y => R.e i y • coeff R G i) Finset.univ fun i _ =>
    (R.mem i).smul (r:=2) (memLp_top_const (coeff R G i))

@[simp] lemma zero : row R (0 : ℝ → E) = 0 := by
  funext y
  simp [row,coeff]

lemma row_sub (h : MemLp G 2 volume) (k : MemLp K 2 volume) :
    row R (G-K) = row R G - row R K := by
  have he (i : Fin R.width) : coeff R (G-K) i = coeff R G i - coeff R K i := by
    simp only [coeff,Pi.sub_apply,smul_sub]
    exact integral_sub (integrable R h i) (integrable R k i)
  funext y
  simp only [row,he,smul_sub,Finset.sum_sub_distrib,Pi.sub_apply]

theorem row_inner (h : MemLp G 2 volume) (x : E) (y : ℝ) :
    ⟪x,row R G y⟫ = row R (fun z => ⟪x,G z⟫) y := by
  have he (i : Fin R.width) :
      ⟪x,coeff R G i⟫ = coeff R (fun z => ⟪x,G z⟫) i := by
    unfold coeff
    rw [← integral_inner (integrable R h i) x]
    simp only [real_inner_smul_right,smul_eq_mul]
  simp only [row,inner_sum,real_inner_smul_right,he,smul_eq_mul]

lemma real_coeff {f : ℝ → ℝ} (hf : MemLp f 2 volume) (i : Fin R.width) :
    coeff R f i = ⟪R.v i,hf.toLp f⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [R.rep i,hf.coeFn_toLp] with z hz hz'
  rw [Real.inner_apply,hz,hz',smul_eq_mul]

theorem exact_projection {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (mem R f).toLp _ = R.Q (hf.toLp _) := by
  rw [R.expansion]
  apply Lp.ext
  refine (mem R f).coeFn_toLp.trans (EventuallyEq.trans ?_
    (Lp.coeFn_fun_finsetSum Finset.univ (fun i => ⟪R.v i,hf.toLp f⟫ • R.v i)).symm)
  filter_upwards [ae_all_iff.mpr R.rep, ae_all_iff.mpr fun i =>
    Lp.coeFn_smul ⟪R.v i,hf.toLp f⟫ (R.v i)] with y he hc
  apply Finset.sum_congr rfl
  intro i _
  rw [hc i,Pi.smul_apply,he i,real_coeff R hf,smul_eq_mul,smul_eq_mul,mul_comm]

theorem contraction {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (∫⁻ y, ‖row R f y‖ₑ ^ 2) ≤ ∫⁻ y, ‖f y‖ₑ ^ 2 := by
  have eq {g : ℝ → ℝ} (hg : MemLp g 2 volume) :
      (∫⁻ y, ‖g y‖ₑ ^ 2) = ‖hg.toLp _‖ₑ ^ 2 := by
    rw [Lp.eNorm_toLp]
    simpa using (eLpNorm_nnreal_pow_eq_lintegral (p:=2) two_ne_zero
      hg.aestronglyMeasurable).symm
  rw [eq (mem R f),eq hf,exact_projection R hf,← ofReal_norm,← ofReal_norm]
  exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (R.contract _)) _

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {S : Type*} [MeasurableSpace S] {g : S → ℝ → E}

lemma coeff_meas (h : Measurable (fun p : S × ℝ => g p.1 p.2)) (i : Fin R.width) :
    Measurable (fun t => coeff R (g t) i) := by
  have hm : Measurable (fun p : S × ℝ => R.e i p.2 • g p.1 p.2) :=
    ((R.meas i).comp measurable_snd).smul h
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem row_meas (h : Measurable (fun p : S × ℝ => g p.1 p.2)) :
    Measurable (fun p : S × ℝ => row R (g p.1) p.2) := by
  unfold row
  exact Finset.measurable_fun_sum _ fun i _ =>
    ((R.meas i).comp measurable_snd).smul ((coeff_meas R h i).comp measurable_fst)

end OrderChain.Rows

#check OrderChain.Rows.exact_projection
#print axioms OrderChain.Rows.exact_projection
#print axioms OrderChain.Rows.row_inner
#print axioms OrderChain.Rows.row_meas
