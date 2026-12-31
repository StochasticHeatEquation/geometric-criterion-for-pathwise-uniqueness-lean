import Actual.RawLimit
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace

abbrev Block := {p : Obs // 2 ≤ p.2.1}
def band (p : Block) : NoiseSet where
  carrier := tile p.val.1 p.val.2
  measurable := tile_meas _ _
  nonnegTime _ h := (NNReal.coe_nonneg _).trans
    (show (start p.val.1 p.val.2:ℝ) ≤ _ by
      rw [start_eq p.property]
      exact h.1.1.le)
  finiteVolume := cell_finite _ _

def cylinder (δ : Index) (k : ℕ) (A : NoiseSet) : Set Point :=
  {z | ((z.1:ℝ),z.2.1) ∈ A.carrier ∧ z.2.2 ∈ Ioi (threshold δ k)}

theorem cylinder_meas (δ : Index) (k : ℕ) (A : NoiseSet) : MeasurableSet (cylinder δ k A) :=
  (A.measurable.preimage ((NNReal.continuous_coe.measurable.comp measurable_fst).prodMk
    measurable_snd.fst)).inter (measurableSet_Ioi.preimage measurable_snd.snd)

theorem cyl_size (δ : Index) (hk : 0 < k) (A : NoiseSet) :
    intensity δ (cylinder δ k A) = volume A.carrier * ENNReal.ofReal (2*(k:ℝ)^2) := by
  let g := fun t : ℝ => (volume : Measure ℝ) (Prod.mk t ⁻¹' A.carrier)
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hg : (∫⁻ t, g (t:ℝ) ∂((volume : Measure ℝ).comap NNReal.toReal)) = volume A.carrier := by
    rw [← he.lintegral_map g,he.map_comap,NNReal.range_coe,Measure.volume_eq_prod,
      Measure.prod_apply A.measurable]
    change (∫⁻ t in Ici (0:ℝ), g t) = ∫⁻ t, g t
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ici (0:ℝ)
    · rw [indicator_of_mem ht]
    have hz : Prod.mk t ⁻¹' A.carrier = ∅ :=
      eq_empty_of_forall_notMem fun y hy => ht (A.nonnegTime _ hy)
    rw [indicator_of_notMem ht]
    simp [g,hz]
  rw [intensity,Measure.prod_apply (cylinder_meas δ k A),← hg,← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t => ?_
  change (volume.prod (marks δ)) ((Prod.mk (t:ℝ) ⁻¹' A.carrier) ×ˢ Ioi (threshold δ k)) = _
  rw [Measure.prod_prod,threshold_mass δ hk]

def cyl (δ : Index) (hk : 0 < k) (A : NoiseSet) : Window δ :=
  ⟨cylinder δ k A,cylinder_meas _ _ _,by
    rw [cyl_size δ hk]
    exact ENNReal.mul_ne_top A.finiteVolume ENNReal.ofReal_ne_top⟩

theorem cyl_real (δ : Index) (hk : 0 < k) (A : NoiseSet) :
    (intensity δ).real (cyl δ hk A).carrier = volume.real A.carrier * (2*(k:ℝ)^2) := by
  rw [measureReal_def,show (cyl δ hk A).carrier = cylinder δ k A from rfl,cyl_size δ hk,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  rfl

variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (hk : 0 < k)

theorem atom_count (p : Block) :
    ∀ᵐ ω ∂P, Limit.raw D (atomic δ hk) ω (address p.val.1 p.val.2) =
      (1/(k:ℝ)) * D.compensated (cyl δ hk (band p)) ω := by
  obtain ⟨⟨i,c⟩,hc⟩ := p
  let A := cyl δ hk (band ⟨(i,c),hc⟩)
  let g := atom (Ω:=Ω) (weight (atomic δ hk)) i c (fun _ => (1:ℝ))
  have he (ν : Measure Point) (ω : Ω) :
      (∫ z in {z : Point | z.1 ≤ stop i c}, g (ω,z) ∂ν) = 1/(k:ℝ) * ν.real A.carrier := by
    have h : (fun z => g (ω,z)) = A.carrier.indicator (fun _ => 1/(k:ℝ)) := by
      funext z
      by_cases h1 : ((z.1:ℝ),z.2.1) ∈ tile i c <;>
        by_cases h2 : z.2.2 ∈ Ioi (threshold δ k) <;>
        (simp only [mem_Ioi] at h2
         simp [A,cyl,cylinder,band,g,atom,lift,weight,atomic,h1,h2,indicator])
    rw [h,setIntegral_eq_integral_of_forall_compl_eq_zero,integral_indicator A.measurable,
      setIntegral_const,smul_eq_mul,mul_comm]
    intro z hz
    exact indicator_of_notMem (fun h : z ∈ A.carrier => hz ((tile_eq hc _ _).mp h.1).1.2) _
  filter_upwards [D.version A] with ω hw
  change Limit.raw D _ ω (address i c) = (1/(k:ℝ)) * D.compensated A ω
  rw [Limit.raw,coordinate_at _ _ hc]
  refine (congrFun (cell_value D (atomic δ hk) hc (le_refl (stop i c))).symm ω).trans ?_
  change (∫ z in {z : Point | z.1 ≤ stop i c}, g (ω,z) ∂D.N ω) -
    (∫ z in {z : Point | z.1 ≤ stop i c}, g (ω,z) ∂intensity δ) = _
  rw [he,he,MarkedPRM.compensated,mul_sub,measureReal_def,hw,ENNReal.toReal_natCast]

end SHEClosed.Actual.Tight
