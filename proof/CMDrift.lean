import CMRecord
import SheTheorem.LocalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The deterministic correction is a contraction from the field L² space
into L¹(P) when the direction has norm one. Its norm estimate here allows
all directions. The grid identity is pathwise even for overlapping slabs. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
namespace DotCM
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}

abbrev fieldMeasure (P : Measure Ω) :=
  (volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))

def reorder (x : Ω × Plane) : ℝ × Ω × ℝ := (x.2.1,x.1,x.2.2)

theorem reorder_mp (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving reorder (P.prod volume) (fieldMeasure P) := by
  let mR := (volume : Measure ℝ)
  have ha := measurePreserving_prodAssoc P mR mR
  have hi : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : Ω × ℝ × ℝ ≃ᵐ (Ω × ℝ) × ℝ)
      (P.prod (mR.prod mR)) ((P.prod mR).prod mR) :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc ha
  have hs : MeasurePreserving Prod.swap (P.prod mR) (mR.prod P) := Measure.measurePreserving_swap
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_prodAssoc mR P mR).comp ((hs.prod (MeasurePreserving.id mR)).comp hi)

def product (φ : PlaneL) (f : ℝ × Ω × ℝ → ℝ) (x : Ω × Plane) :=
  f (reorder x) * φ x.2

def correction (φ : PlaneL) (f : ℝ × Ω × ℝ → ℝ) (ω : Ω) :=
  ∫ z : Plane, product φ f (ω,z) ∂volume

variable {f g : ℝ × Ω × ℝ → ℝ} (φ : PlaneL)

theorem product_mem (hf : MemLp f 2 (fieldMeasure P)) :
    Integrable (product φ f) (P.prod volume) :=
  (hf.comp_measurePreserving (reorder_mp P)).integrable_mul
    ((Lp.memLp φ).comp_measurePreserving measurePreserving_snd)

theorem correction_bound (hf : MemLp f 2 (fieldMeasure P)) (hg : MemLp g 2 (fieldMeasure P)) :
    eLpNorm (correction φ f - correction φ g) 1 P ≤
      eLpNorm (f-g) 2 (fieldMeasure P) * eLpNorm (⇑φ) 2 volume := by
  let d := (f-g) ∘ (reorder (Ω:=Ω))
  let v := (⇑φ) ∘ (Prod.snd : Ω × Plane → Plane)
  have hs : MeasurePreserving (Prod.snd : Ω × Plane → Plane) (P.prod volume) volume :=
    measurePreserving_snd
  have hd : MemLp d 2 (P.prod volume) := (hf.sub hg).comp_measurePreserving (reorder_mp P)
  have hv : MemLp v 2 (P.prod volume) := (Lp.memLp φ).comp_measurePreserving hs
  have hb : eLpNorm (d * v) 1 (P.prod volume) ≤
      eLpNorm d 2 (P.prod volume) * eLpNorm v 2 (P.prod volume) :=
    eLpNorm_smul_le_mul_eLpNorm (p:=2) (q:=2) (r:=1)
      hd.aestronglyMeasurable hv.aestronglyMeasurable
  have hd' : eLpNorm d 2 (P.prod volume) = eLpNorm (f-g) 2 (fieldMeasure P) :=
    eLpNorm_comp_measurePreserving (hf.sub hg).aestronglyMeasurable (reorder_mp P)
  have hv' : eLpNorm v 2 (P.prod volume) = eLpNorm (⇑φ) 2 volume :=
    eLpNorm_comp_measurePreserving (Lp.memLp φ).aestronglyMeasurable hs
  rw [hd',hv'] at hb
  refine le_trans ?_ hb
  rw [eLpNorm_one_eq_lintegral_eNorm,eLpNorm_one_eq_lintegral_eNorm,
    lintegral_prod _ (hd.integrable_mul hv).aestronglyMeasurable.eNorm]
  apply lintegral_mono_ae
  filter_upwards [(product_mem φ hf).prod_right_ae,(product_mem φ hg).prod_right_ae]
    with ω hf' hg'
  simp only [Pi.sub_apply,correction]
  rw [← integral_sub hf' hg']
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  · exact le_of_eq (lintegral_congr fun z => by simp [d,v,product,sub_mul])
  · exact (hd.integrable_mul hv).aestronglyMeasurable
  · exact (product_mem φ hf).integral_prod_left.aestronglyMeasurable.sub
      (product_mem φ hg).integral_prod_left.aestronglyMeasurable

theorem correction_limit {f : ℕ → ℝ × Ω × ℝ → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (fieldMeasure P)) (hg : MemLp g 2 (fieldMeasure P))
    (ht : Tendsto (fun i => (hf i).toLp (f i)) atTop (𝓝 (hg.toLp g))) :
    TendstoInMeasure P (fun i => correction φ (f i)) atTop (correction φ g) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mp ht
  have h' := ENNReal.Tendsto.mul_const h (Or.inr (Lp.memLp φ).eLpNorm_lt_top.ne)
  rw [zero_mul] at h'
  exact tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun _ => zero_le) (fun i => correction_bound φ (hf i) hg))

def directionIntegral (φ : PlaneL) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (t : ℝ≥0) : ℝ :=
  ∫ s in Ioc (0:ℝ) (t:ℝ), ∫ y : ℝ, H s.toNNReal ω y * φ (s,y) ∂volume

theorem correction_window {H : ℝ≥0 → Ω → ℝ → ℝ}
    (h : MemLp (zeroExtendField H) 2 (fieldMeasure P)) :
    ∀ᵐ ω ∂P, Continuous (directionIntegral φ H ω) ∧
      ∀ t, correction φ (zeroExtendField (timeWindow 0 t H)) ω =
        directionIntegral φ H ω t := by
  filter_upwards [(product_mem φ h).prod_right_ae] with ω hω
  let l := fun z : Plane => zeroExtendField H (z.1,ω,z.2) * φ z
  have hl : Integrable l ((volume : Measure ℝ).prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hω
  let r := fun s : ℝ => ∫ y : ℝ, l (s,y) ∂volume
  have hr : Integrable r volume := hl.integral_prod_left
  have er (t : ℝ≥0) :
      directionIntegral φ H ω t = ∫ s in Ioc (0:ℝ) (t:ℝ), r s := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp only [r,l,zeroExtendField,ite_eq_left hs.1.le]
  constructor
  · have e : directionIntegral φ H ω = fun t : ℝ≥0 => ∫ s in (0:ℝ)..(t:ℝ), r s := by
      funext t
      rw [intervalIntegral.integral_of_le t.coe_nonneg,er]
    rw [e]
    exact (hr.continuous_primitive 0).comp NNReal.continuous_coe
  intro t
  let B := Ioc (0:ℝ) (t:ℝ)
  let D : Set Plane := Prod.fst ⁻¹' B
  have hB : MeasurableSet B := measurableSet_Ioc
  have hD : MeasurableSet D := measurable_fst hB
  have e : (fun z : Plane => product φ (zeroExtendField (timeWindow 0 t H)) (ω,z)) =
      D.indicator l := by
    funext z
    have ha : z.1.toNNReal ∈ Ioc 0 t ↔ z.1 ∈ B :=
      and_congr Real.toNNReal_pos Real.toNNReal_le_iff_le_coe
    by_cases hz : z.1 ∈ B
    · have hpos : 0 ≤ z.1 := hz.1.le
      rw [indicator_of_mem (show z ∈ D from hz)]
      simp [product,reorder,zeroExtendField,timeWindow,hpos,ha.mpr hz,l]
    rw [indicator_of_notMem (show z ∉ D from hz)]
    simp [product,reorder,zeroExtendField,timeWindow,mt ha.mp hz]
  rw [correction,e,Measure.volume_eq_prod,integral_prod _ (hl.indicator hD),er,
    ← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards with s
  by_cases hs : s ∈ B <;> simp [D,r,indicator,hs]

/-- Deterministic compensation of an elementary grid. -/
theorem grid_correction (a : GridRep P F) (ω : Ω) :
    correction φ (a.grid.productField a.data) ω =
      ∑ i, ∑ j, (a.data i).coeff j ω *
        ⟪ind (((a.data i).cell j).rectangle (a.grid.left i) (a.grid.right i)),φ⟫ := by
  let A := fun (i : Fin a.count) (j : Fin (a.data i).count) => ((a.data i).cell j).rectangle (a.grid.left i) (a.grid.right i)
  let u := fun (i : Fin a.count) (j : Fin (a.data i).count) => (A i j).carrier.indicator (fun z => (a.data i).coeff j ω * φ z)
  have hu (i j) : Integrable (u i j) volume :=
    (integrable_indicator_iff (A i j).measurable).mpr
      ((integrableOn_Lp_of_measure_ne_top φ (by norm_num) (A i j).finiteVolume).const_mul
        ((a.data i).coeff j ω))
  have he : (fun z : Plane => product φ (a.grid.productField a.data) (ω,z)) =
      fun z => ∑ i, ∑ j, u i j z := by
    funext z
    simp only [product,reorder,ElementaryGrid.productField,ElementaryGrid.field,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases ht : z.1 ∈ Ioc (a.grid.left i : ℝ) (a.grid.right i : ℝ)
    · rw [indicator_of_mem ht,ElementarySlab.spatial,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by
        by_cases hy : z.2 ∈ ((a.data i).cell j).carrier <;>
          simp [u,A,SpatialCell.rectangle,indicator,ht,hy]
    rw [indicator_of_notMem ht,zero_mul]
    symm
    exact Finset.sum_eq_zero fun j _ => by simp [u,A,SpatialCell.rectangle,indicator,ht]
  rw [correction,he,integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hu i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hu i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold u
  rw [integral_indicator (A i j).measurable,integral_const_mul]
  exact congrArg ((a.data i).coeff j ω * ·)
    (L2.inner_indicatorConstLp_one (A i j).measurable (A i j).finiteVolume φ).symm

end DotCM

#print axioms DotCM.correction_limit
#print axioms DotCM.correction_window
#print axioms DotCM.grid_correction
