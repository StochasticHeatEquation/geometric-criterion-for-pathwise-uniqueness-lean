import DS5GateEquations09
import DS5FinalMoments

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified SheTheorem
open Unified.Stable DS5.Box DS5.Mass DS5.Moments
open scoped NNReal ENNReal
namespace DS5.Gate09
set_option maxHeartbeats 1900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} {γ q c C ε ξ : ℝ} {u : Paths.Field Ω} {i : Stable.Index}

def boxed (S : Ω → Measure XY) (mS : Measurable S) : Kernel Ω XY := ⟨S,mS⟩

theorem inside_box {p : XY} (hp : p ∈ DS5.Mass.B) : DotCM.Mix.sourceBox p := by
  have ht : (p.1:ℝ) ∈ Icc (1/4:ℝ) (1/2) := hp.1
  have hx : p.2 ∈ Icc (-(1/4):ℝ) (1/4) := hp.2
  refine ⟨⟨NNReal.coe_pos.mp (by linarith [ht.1]),?_⟩,(abs_le.mpr hx).trans (by norm_num)⟩
  exact_mod_cast (show (p.1:ℝ) ≤ 1 by linarith [ht.2])

theorem white_carrier (ξ γ : ℝ) (u : Paths.Field Ω) (z : Ω) :
    ∀ᵐ p ∂DS5.Mass.white ξ γ u z, p ∈ DS5.Mass.B :=
  (withDensity_absolutelyContinuous _ _).ae_le DS5.Mass.inside

theorem mark_carrier (D : MarkedPRM i P G) (ε ξ γ : ℝ) (u : Paths.Field Ω) :
    ∀ᵐ z ∂P, ∀ᵐ p ∂DS5.Mass.marked D ε ξ γ u z, p ∈ DS5.Mass.B := by
  let A := markBox i ε
  filter_upwards [First.first_at D A] with z hz
  by_cases he : z ∈ First.present D A
  · have h := (hz he).1.1.1
    have mem : (First.τ D A z, First.loc D A z) ∈ DS5.Mass.B := ⟨h.1,h.2.1⟩
    unfold DS5.Mass.marked
    have null : Measure.dirac (First.τ D A z,First.loc D A z) (DS5.Mass.B)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ DS5.Mass.B_meas.compl,
        indicator_of_notMem (notMem_compl_iff.mpr mem)]
    rw [ae_iff,Measure.smul_apply]
    exact (congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal (actualMass D ε ξ γ u z) • r) null).trans
      (smul_zero _)
  change z ∉ First.present D (markBox i ε) at he
  simp [DS5.Mass.marked,actualMass,First.read,he]

theorem boxed_source {S : Ω → Measure XY} (mS : Measurable S)
    (carrier : ∀ᵐ z ∂P, ∀ᵐ p ∂S z, p ∈ DS5.Mass.B)
    (fin : ∀ᵐ z ∂P, IsFiniteMeasure (S z))
    (hq : 1 < q) (src : Bounds P G q c C (fun z => (S z).real DS5.Mass.B)) :
    DotCM.Mix.supportedBox P (boxed S mS) ∧
    (∀ᵐ z ∂P, (boxed S mS z).real univ = (S z).real DS5.Mass.B) ∧
    (∫⁻ z, boxed S mS z univ ^ q ∂P) < ∞ := by
  have eq : ∀ᵐ z ∂P, (boxed S mS z).real univ = (S z).real DS5.Mass.B := by
    filter_upwards [carrier] with z hz
    change (S z).real univ = _
    have e := congrArg (fun μ : Measure XY => μ univ) (Measure.restrict_eq_self_of_ae_mem hz)
    simp only [Measure.restrict_apply_univ] at e
    rw [measureReal_def,measureReal_def,e]
  refine ⟨carrier.mono (fun z hz => hz.mono fun _ hp => inside_box hp),eq,?_⟩
  have ae : (fun z => boxed S mS z univ ^ q) =ᵐ[P]
      (fun z => ENNReal.ofReal ((S z).real DS5.Mass.B ^ q)) := by
    filter_upwards [eq,fin] with z hz hfin
    rw [← hz,measureReal_def,ENNReal.toReal_rpow,ENNReal.ofReal_toReal]
    exact ENNReal.rpow_ne_top_of_nonneg (zero_lt_one.trans hq).le (measure_ne_top (S z) _)
  rw [lintegral_congr_ae ae]
  apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_norm _).mp src.2.1.2)
  exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (le_abs_self _)

#print axioms inside_box
#print axioms white_carrier
#print axioms mark_carrier
#print axioms boxed_source
end DS5.Gate09
