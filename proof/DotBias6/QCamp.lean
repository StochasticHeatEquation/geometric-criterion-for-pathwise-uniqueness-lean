import DotBias6.FeeProj
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}
variable {X Y : Paths.Process Ω} {Z L K : ℝ≥0 → Ω → ℝ}


def weighted (R : Ω → ℝ≥0 → ℝ → ℝ) (g : Ω × Point → ℝ) (z : Ω × Point) :=
  (1+tiltB R z)*g z

structure QCamp (D : MarkedPRM a P F) (Q : Measure Ω) (R : Ω → ℝ≥0 → ℝ → ℝ)
    (T : ℝ≥0) : Prop where
  ac : Q ≪ P
  probability : IsProbabilityMeasure Q
  pred : MarkedPredictable F (tiltB R)
  nonneg : ∀ z, 0 ≤ tiltB R z
  test : ∀ {g : Ω × Point → ℝ}, MarkedPredictable F g → (∀ z, T < z.2.1 → g z = 0) →
    (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (g (ω,p)) ∂D.N ω ∂Q) =
      ∫⁻ ω, ∫⁻ p, ENNReal.ofReal (weighted R g (ω,p)) ∂intensity a ∂Q

theorem remove_before (T : ℝ≥0) {f : Point → ℝ}
    (h : ∀ p, T < p.1 → f p = 0) (N : Measure Point) :
    (∫⁻ p, ENNReal.ofReal (f p) ∂N) = ∫⁻ p in before T, ENNReal.ofReal (f p) ∂N := by
  rw [← lintegral_indicator (before_meas T)]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ before T
  · rw [indicator_of_mem hp]
  · rw [indicator_of_notMem hp,h p (lt_of_not_ge hp),ENNReal.ofReal_zero]

theorem pos_z (a : Index) : ∀ᵐ p ∂intensity a, 0 < p.2.2 := by
  have h0 : intensity a (univ ×ˢ univ ×ˢ Iic 0) = 0 := by
    rw [intensity_rectangle,marks_nonpositive,mul_zero,mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with p hp
  exact lt_of_not_ge fun h => hp ⟨trivial,trivial,h⟩

theorem qcamp_mass (mc : StableMassChange D X Y T Z Q R L K) (hac : Q ≪ P) :
    QCamp D Q R T := by
  have hp := predictable_lift mc.predictable
  have hn (z : Ω × Point) : 0 ≤ tiltB R z := mul_nonneg (mc.nonneg _ _ _) (le_max_right ..)
  refine ⟨hac,mc.probability,hp,hn,?_⟩
  intro g hg hz
  let k := fun z : (ℝ≥0 × Ω) × ℝ × ℝ => ENNReal.ofReal (g (z.1.2,z.1.1,z.2))
  have hc := mc.compensator k (Measurable.ennreal_ofReal hg)
  have hm : Measurable (weighted R g) := (measurable_const.add hp.measurable).mul hg.measurable
  have he (ω : Ω) : (∫⁻ p, ENNReal.ofReal (weighted R g (ω,p)) ∂intensity a) =
      ∫⁻ p in before T, ENNReal.ofReal (weighted R g (ω,p)) ∂intensity a :=
    remove_before T (fun p ht => by simp [weighted,hz (ω,p) ht]) _
  simp_rw [fun ω => remove_before T (f := fun p => g (ω,p)) (fun p ht => hz (ω,p) ht) (D.N ω),he]
  rw [← lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  refine hc.trans ?_
  apply lintegral_congr_ae
  have hh : ∀ᵐ z ∂Q.prod ((intensity a).restrict (before T)), 0 < z.2.2.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (pos_z a))
  filter_upwards [hh] with z hz'
  change _ = ENNReal.ofReal ((1+tiltB R z)*g z)
  rw [ENNReal.ofReal_mul (add_nonneg zero_le_one (hn z))]
  simp [tiltB, max_eq_left hz'.le,mul_comm,k,rearrange]

#print axioms qcamp_mass
end DotBias6
