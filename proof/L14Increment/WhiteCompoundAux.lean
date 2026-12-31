import Actual.AtomicCLT
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment.WhiteCompoundAux

def phase (t r : ℝ) : ℂ := Complex.exp ((t*r:ℝ)*Complex.I)
def cumulant (t r : ℝ) : ℂ := phase t r - 1 - ((t*r:ℝ):ℂ)*Complex.I

theorem phase_cont (t : ℝ) : Continuous (phase t) := by unfold phase; fun_prop
theorem cumulant_cont (t : ℝ) : Continuous (cumulant t) := by unfold cumulant phase; fun_prop
theorem phase_norm (t r : ℝ) : ‖phase t r‖ = 1 := by
  simp [phase,Complex.norm_exp]

theorem cumulant_bound (t r : ℝ) : ‖cumulant t r‖ ≤ 2 + |t| * |r| := by
  unfold cumulant
  calc
    _ ≤ ‖phase t r - 1‖ + ‖((t*r:ℝ):ℂ)*Complex.I‖ := norm_sub_le _ _
    _ ≤ (‖phase t r‖ + ‖(1:ℂ)‖) + ‖((t*r:ℝ):ℂ)*Complex.I‖ :=
      add_le_add (norm_sub_le _ _) le_rfl
    _ = _ := by rw [phase_norm,norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,Complex.norm_I,mul_one]; norm_num

theorem integral_fibers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {A : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] (f : SimpleFunc A ℝ) (g : ℝ → E) :
    (∫ x, g (f x) ∂μ) =
      ∑ r : f.range, μ.real (f ⁻¹' {(r:ℝ)}) • g r := by
  classical
  have he (x : A) : g (f x) =
      ∑ r : f.range, (f ⁻¹' {(r:ℝ)}).indicator (fun _ => g r) x := by
    let i : f.range := ⟨f x,SimpleFunc.mem_range_self f x⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro j hj hji
      apply indicator_of_notMem
      intro h
      exact hji (Subtype.ext (mem_singleton_iff.mp h).symm)
    · simp
  simp_rw [he]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro r hr
    rw [integral_indicator (f.measurableSet_preimage _),setIntegral_const]
  · intro r hr
    exact (integrable_const (g r)).indicator (f.measurableSet_preimage _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index}

def SWin (D : MarkedPRM a P F) (B : Window a) (f : Point → ℝ) (ω : Ω) : ℝ :=
  (∫ x in B.carrier, f x ∂D.N ω) - ∫ x in B.carrier, f x ∂intensity a

def fiberWindow (B : Window a) (f : SimpleFunc Point ℝ) (r : f.range) : Window a :=
  ⟨B.carrier ∩ f ⁻¹' {(r:ℝ)},B.measurable.inter (f.measurableSet_preimage _),
    ne_top_of_le_ne_top B.finite (measure_mono inter_subset_left)⟩

theorem fibers_disjoint (B : Window a) (f : SimpleFunc Point ℝ) :
    Pairwise (fun r s : f.range => Disjoint (fiberWindow B f r).carrier (fiberWindow B f s).carrier) := by
  intro r s hrs
  refine disjoint_left.mpr fun x hx hy => hrs (Subtype.ext ?_)
  exact (mem_singleton_iff.mp hx.2).symm.trans (mem_singleton_iff.mp hy.2)

theorem simple_sum (D : MarkedPRM a P F) (B : Window a) (f : SimpleFunc Point ℝ) :
    SWin D B f =ᵐ[P] (fun ω => ∑ r : f.range, (r:ℝ) * D.compensated (fiberWindow B f r) ω) := by
  classical
  filter_upwards [D.version B,ae_all_iff.mpr (fun r : f.range => D.version (fiberWindow B f r))]
    with ω hB hr
  let : IsFiniteMeasure ((D.N ω).restrict B.carrier) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hB]; exact ENNReal.natCast_lt_top _⟩
  let : IsFiniteMeasure ((intensity a).restrict B.carrier) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact lt_top_iff_ne_top.mpr B.finite⟩
  unfold SWin
  have e₁ := integral_fibers (μ:=(D.N ω).restrict B.carrier) f (fun r => r)
  have e₂ := integral_fibers (μ:=(intensity a).restrict B.carrier) f (fun r => r)
  rw [e₁,e₂,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [measureReal_def,measureReal_def,Measure.restrict_apply (f.measurableSet_preimage _),
    Measure.restrict_apply (f.measurableSet_preimage _),inter_comm (f ⁻¹' {(r:ℝ)}) B.carrier]
  change ((D.N ω) (fiberWindow B f r).carrier).toReal • (r:ℝ) -
      ((intensity a) (fiberWindow B f r).carrier).toReal • (r:ℝ) = _
  rw [hr r,ENNReal.toReal_natCast]
  unfold MarkedPRM.compensated
  simp only [smul_eq_mul,measureReal_def]
  ring

theorem simple_cf (D : MarkedPRM a P F) (B : Window a) (f : SimpleFunc Point ℝ) (t : ℝ) :
    charFun (P.map (SWin D B f)) t =
      Complex.exp (∫ x in B.carrier, cumulant t (f x) ∂intensity a) := by
  classical
  let W := fiberWindow B f
  let g := fun (r : f.range) (n : ℕ) => (r:ℝ)*((n:ℝ)-(intensity a).real (W r).carrier)
  let X := fun r => g r ∘ D.count (W r)
  have hg (r : f.range) : Measurable (g r) := .of_discrete
  have hm (r : f.range) : AEMeasurable (X r) P := ((hg r).comp (D.measurable _)).aemeasurable
  have hi : iIndepFun X P := (SHEClosed.Actual.Tight.counts_indep D W (fibers_disjoint B f)).comp g hg
  have : IsFiniteMeasure ((intensity a).restrict B.carrier) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact lt_top_iff_ne_top.mpr B.finite⟩
  rw [Measure.map_congr (simple_sum D B f)]
  change charFun (P.map (fun ω => ∑ r, X r ω)) t = _
  rw [hi.charFun_map_fun_sum_eq_prod hm,Finset.prod_apply,integral_fibers f (cumulant t),Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro r hr
  have e := SHEClosed.Actual.Tight.poisson_cf (D.measurable (W r)) (D.law (W r)) (r:ℝ) t
  change charFun (P.map (fun ω => (r:ℝ)*((D.count (W r) ω:ℝ) -
    (intensity a).real (W r).carrier))) t = _
  have eNN : (((intensity a) (W r).carrier).toNNReal:ℝ) =
      (intensity a).real (W r).carrier := rfl
  rw [eNN] at e
  have e' : charFun (P.map (fun ω => (r:ℝ)*((D.count (W r) ω:ℝ) -
    (intensity a).real (W r).carrier))) t =
      Complex.exp (((intensity a).real (W r).carrier : ℂ) * cumulant t r) := by
    simpa only [cumulant,phase,mul_comm t (r:ℝ)] using e
  rw [e']
  congr 1
  simp only [measureReal_def,Measure.restrict_apply (f.measurableSet_preimage _),Complex.real_smul]
  rw [inter_comm (f ⁻¹' {(r:ℝ)}) B.carrier]
  rfl

#print axioms simple_cf
end SHEUnified.L14Increment.WhiteCompoundAux
