import Unified.DotTakeover.G04Laplace.G04WeightedMeasR5
import Unified.DotTakeover.G04Laplace.G04OccMeasR3
import Unified.DotTakeover.G04Laplace.G04LossAtR2
open MeasureTheory Set Filter Unified SheTheorem Unified.Stable
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Weights
open ArcTest SourceR2
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {V : Paths.Process Ω}
    {s t : ℝ≥0} {A : Set Ω}

def cellSet (s t : ℝ≥0) (A : Set Ω) : Set (ℝ≥0 × Ω) := Ioc s t ×ˢ A

theorem cellSet_pred (hA : MeasurableSet[F s] A) :
    MeasurableSet[F.predictable] (cellSet s t A) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time
  have he : cellSet s t A = (Ioi s ×ˢ A) ∩ {q : ℝ≥0 × Ω | q.1 ≤ t} := by
    ext q; simp [cellSet]; tauto
  rw [he]
  exact (measurableSet_predictable_Ioi_prod hA).inter (measurableSet_le ht measurable_const)

def cellMark (V : Paths.Process Ω) (s t : ℝ≥0) (A : Set Ω) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Domain Ω → ℝ≥0∞ := (Prod.fst ⁻¹' cellSet s t A).indicator (jumpLaplaceWeight V R f)

theorem cellMark_pred (ha : Adapted F V) (hA : MeasurableSet[F s] A) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable[F.predictable.prod inferInstance] (cellMark V s t A R f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact (jumpLaplaceWeight_pred ha R f).indicator (measurable_fst (cellSet_pred hA))

def cellWeight (V : Paths.Process Ω) (s t : ℝ≥0) (A : Set Ω) (R : ℝ) (f : ℝ →ᵇ ℝ)
    (z : Ω × (ℝ × ℝ)) : ℝ≥0∞ :=
  (cellSet s t A).indicator (fun p => ENNReal.ofReal (Real.exp (-max (weightedLeft V R f p) 0)))
    (z.2.1.toNNReal,z.1)

def cellHeat (R : ℝ) (f : ℝ →ᵇ ℝ) (p : ℝ × ℝ) : ℝ :=
    Mild.heat f (R-(p.1.toNNReal:ℝ)) p.2

theorem cellHeat_meas (R : ℝ) (f : ℝ →ᵇ ℝ) : Measurable (cellHeat R f) := by
  have hm : Measurable (fun p : ℝ × ℝ => (R-(p.1.toNNReal:ℝ),p.2)) :=
    (measurable_const.sub (measurable_coe_nnreal_real.comp measurable_fst.real_toNNReal)).prodMk measurable_snd
  exact @Measurable.comp _ _ _ _ _ _ (fun p : ℝ × ℝ => Mild.heat f p.1 p.2)
    (fun p : ℝ × ℝ => (R-(p.1.toNNReal:ℝ),p.2)) (Mild.heat_cont f).measurable hm

theorem cellHeat_nonneg (R : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (p : ℝ × ℝ) :
    0 ≤ cellHeat R f p := G04.Dual.Forward.heat_nn f hf _ _

theorem cellWeight_meas (ha : Adapted F V) (hA : MeasurableSet[F s] A) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable (cellWeight V s t A R f) := by
  have h := (weightedLeft_pred ha R f).mono (SheTheorem.predictable_le_ambient F) le_rfl
  have hS : MeasurableSet (cellSet s t A) := (SheTheorem.predictable_le_ambient F) _ (cellSet_pred hA)
  unfold cellWeight
  exact (((h.max measurable_const).neg.exp.ennreal_ofReal).indicator hS).comp
    (measurable_snd.fst.real_toNNReal.prodMk measurable_fst)

theorem cellWeight_le_one (V : Paths.Process Ω) (s t : ℝ≥0) (A : Set Ω) (R : ℝ)
    (f : ℝ →ᵇ ℝ) (z : Ω × (ℝ × ℝ)) : cellWeight V s t A R f z ≤ 1 := by
  unfold cellWeight
  by_cases he : (z.2.1.toNNReal,z.1) ∈ cellSet s t A
  · rw [indicator_of_mem he]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
  · rw [indicator_of_notMem he]
    exact zero_le_one

def cellDrift (V : Paths.Process Ω) (s t : ℝ≥0) (A : Set Ω) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Ω × (ℝ × ℝ) → ℝ≥0∞ :=
  fun z => cellWeight V s t A R f z * ENNReal.ofReal (cellHeat R f z.2)

def cellComp (b : Branch) (ε : ℝ) (V : Paths.Process Ω) (s t : ℝ≥0) (A : Set Ω)
    (R : ℝ) (f : ℝ →ᵇ ℝ) : Ω × (ℝ × ℝ) → ℝ≥0∞ :=
  fun z => cellWeight V s t A R f z *
    ∫⁻ w, ENNReal.ofReal (loss (cellHeat R f z.2*w)) ∂b.rate ε

def cellSymbol (b : Branch) (ε : ℝ) (V : Paths.Process Ω) (s t : ℝ≥0) (A : Set Ω)
    (R : ℝ) (f : ℝ →ᵇ ℝ) : Ω × (ℝ × ℝ) → ℝ≥0∞ :=
  fun z => cellWeight V s t A R f z * ENNReal.ofReal (b.symbol ε (cellHeat R f z.2))

theorem cellDrift_meas (ha : Adapted F V) (hA : MeasurableSet[F s] A) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable (cellDrift V s t A R f) :=
  (cellWeight_meas ha hA R f).mul ((cellHeat_meas R f).comp measurable_snd).ennreal_ofReal

theorem cellComp_meas (ha : Adapted F V) (hA : MeasurableSet[F s] A) (b : Branch)
    {ε : ℝ} (he : 0 < ε) (R : ℝ) (f : ℝ →ᵇ ℝ) :
    Measurable (cellComp b ε V s t A R f) := by
  let : IsFiniteMeasure (b.rate ε) := Branch.rate_finite b he
  have hl : Measurable loss := by unfold loss; fun_prop
  have hpair : Measurable (fun z : (Ω × (ℝ × ℝ)) × ℝ =>
      ENNReal.ofReal (loss (cellHeat R f z.1.2*z.2))) :=
    (hl.comp (((cellHeat_meas R f).comp measurable_fst.snd).mul measurable_snd)).ennreal_ofReal
  exact (cellWeight_meas ha hA R f).mul hpair.lintegral_prod_right'

theorem symbol_nonneg (b : Branch) (ε : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ b.symbol ε x := by
  cases b with
  | linear => exact hx
  | stable j => exact integral_nonneg fun _ => rem_nonneg _

theorem cellComp_split (b : Branch) {ε : ℝ} (he : 0 < ε) (R : ℝ) (f : ℝ →ᵇ ℝ)
    (hf : ∀ x, 0 ≤ f x) (z : Ω × (ℝ × ℝ)) :
    ENNReal.ofReal (b.drift ε) * cellDrift V s t A R f z =
      cellComp b ε V s t A R f z + cellSymbol b ε V s t A R f z := by
  have hx := cellHeat_nonneg R f hf z.2
  obtain ⟨hi,eq⟩ := loss_identity_at b he hx
  have hn : ∀ᵐ w ∂b.rate ε, 0 ≤ loss (cellHeat R f z.2*w) := by
    cases b with
    | linear => simp [Branch.rate]
    | stable j =>
      filter_upwards [ae_restrict_mem (μ:=marks j) measurableSet_Ici] with w hw
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx (he.le.trans hw))))
  have hs := symbol_nonneg b ε hx
  unfold cellDrift cellComp cellSymbol
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,← mul_add,← ENNReal.ofReal_add
    (integral_nonneg_of_ae hn) hs,show
      (∫ w, loss (cellHeat R f z.2*w) ∂b.rate ε) + b.symbol ε (cellHeat R f z.2) =
        b.drift ε*cellHeat R f z.2 by linarith,
    ENNReal.ofReal_mul (b.drift_nonneg he)]
  ac_rfl

theorem cellComp_finite (b : Branch) {ε : ℝ} (he : 0 < ε) (R : ℝ) (f : ℝ →ᵇ ℝ)
    (hf : ∀ x, 0 ≤ f x) (z : Ω × (ℝ × ℝ)) :
    cellComp b ε V s t A R f z ≠ ∞ := by
  have h := cellComp_split (V:=V) (s:=s) (t:=t) (A:=A) b he R f hf z
  have hfin : ENNReal.ofReal (b.drift ε)*cellDrift V s t A R f z ≠ ∞ := by
    unfold cellDrift
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ne_top_of_le_ne_top (by norm_num) (cellWeight_le_one V s t A R f z))
        ENNReal.ofReal_ne_top)
  apply ne_top_of_le_ne_top hfin
  rw [h]
  exact le_add_of_nonneg_right zero_le

theorem cellSymbol_meas (ha : Adapted F V) (hA : MeasurableSet[F s] A) (b : Branch)
    {ε : ℝ} (he : 0 < ε) (R : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    Measurable (cellSymbol b ε V s t A R f) := by
  have eq : cellSymbol b ε V s t A R f =
      fun z => ENNReal.ofReal (b.drift ε)*cellDrift V s t A R f z - cellComp b ε V s t A R f z := by
    funext z
    rw [cellComp_split b he R f hf,ENNReal.add_sub_cancel_left (cellComp_finite b he R f hf z)]
  rw [eq]
  exact (measurable_const.mul (cellDrift_meas ha hA R f)).sub (cellComp_meas ha hA b he R f)

theorem cellMark_read (j : Index) (ε : ℝ) (V : Paths.Process Ω) (s t : ℝ≥0) (A : Set Ω)
    (R : ℝ) (f : ℝ →ᵇ ℝ) (ω : Ω) (p : ℝ × ℝ) :
    markReadGeneral j ε (cellMark V s t A R f) ω p = cellComp (.stable j) ε V s t A R f (ω,p) := by
  unfold markReadGeneral cellComp
  rw [← lintegral_const_mul' _ _ (ne_top_of_le_ne_top (by norm_num) (cellWeight_le_one V s t A R f (ω,p)))]
  apply lintegral_congr
  intro z
  by_cases hp : (p.1.toNNReal,ω) ∈ cellSet s t A
  · have hp' : ((p.1.toNNReal,ω),p.2,z) ∈ Prod.fst ⁻¹' cellSet s t A := hp
    simp only [cellMark,cellWeight,indicator_of_mem hp,indicator_of_mem hp',jumpLaplaceWeight,cellHeat]
    rw [mul_comm z (Mild.heat f (R-(p.1.toNNReal:ℝ)) p.2)]
  · have hp' : ((p.1.toNNReal,ω),p.2,z) ∉ Prod.fst ⁻¹' cellSet s t A := hp
    simp only [cellMark,cellWeight,indicator_of_notMem hp,indicator_of_notMem hp',zero_mul]

end G04.Dual.Weights
#print axioms G04.Dual.Weights.cellSet_pred
#print axioms G04.Dual.Weights.cellMark_pred
#print axioms G04.Dual.Weights.cellWeight_meas
#print axioms G04.Dual.Weights.cellComp_split
#print axioms G04.Dual.Weights.cellComp_meas
#print axioms G04.Dual.Weights.cellSymbol_meas
#print axioms G04.Dual.Weights.cellMark_read
