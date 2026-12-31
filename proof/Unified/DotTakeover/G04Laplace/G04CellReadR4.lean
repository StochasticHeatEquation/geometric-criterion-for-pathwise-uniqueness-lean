import Unified.DotTakeover.G04Laplace.G04CellMarkR3
import Unified.DotTakeover.G04Laplace.G04DualCellExpR6
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 600000
namespace G04.Dual.Weights
open ArcTest SourceR2
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {V : Paths.Process Ω}
    {s t : ℝ≥0} {A : Set Ω} {ω : Ω}

/-- Physical accepted marks for a cell; positive physical mark and positive
time are part of the original interlacing witness. -/
theorem weightedJumpLoss_nonneg (R : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (i : Hit) (hz : 0 ≤ i.z) : 0 ≤ weightedJumpLoss (fun a => V a ω) R f i :=
  mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hz (G04.Dual.Forward.heat_nn f hf _ _)))))

def cellLoss (V : Paths.Process Ω) (s t : ℝ≥0) (R : ℝ) (f : ℝ →ᵇ ℝ)
    (ω : Ω) (l : List Hit) : ℝ :=
  ((l.filter fun i => decide ((s:ℝ) < i.s ∧ i.s ≤ (t:ℝ))).map
    (weightedJumpLoss (fun a => V a ω) R f)).sum

theorem cellLoss_nonneg (R : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (l : List Hit) (hz : ∀ i ∈ l, 0 ≤ i.z) :
    0 ≤ cellLoss V s t R f ω l := by
  unfold cellLoss
  apply List.sum_nonneg
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact weightedJumpLoss_nonneg R f hf i (hz i (List.mem_filter.mp hi).1)

theorem cellMark_pay (R : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hc : IsCadlag (fun a => V a ω)) (l : List Hit) (hl : ∀ i ∈ l, 0 ≤ i.s ∧ 0 ≤ i.z) :
    generalPay (cellMark V s t A R f) ω l =
      A.indicator (fun ω => ENNReal.ofReal (cellLoss V s t R f ω l)) ω := by
  classical
  by_cases hA : ω ∈ A
  · rw [indicator_of_mem hA]
    induction l with
    | nil => simp [generalPay,cellLoss]
    | cons i l ih =>
      have hi := hl i (List.mem_cons_self ..)
      have ht : ∀ i ∈ l, 0 ≤ i.s ∧ 0 ≤ i.z := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hind := ih ht
      have eq : i.s.toNNReal ∈ Ioc s t ↔ (s:ℝ) < i.s ∧ i.s ≤ (t:ℝ) := by
        change (s < i.s.toNNReal ∧ i.s.toNNReal ≤ t) ↔ ((s:ℝ) < i.s ∧ i.s ≤ (t:ℝ))
        rw [← NNReal.coe_lt_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ hi.1]
      by_cases hmem : (s:ℝ) < i.s ∧ i.s ≤ (t:ℝ)
      · have hcell : ((i.s.toNNReal,ω),i.y,i.z) ∈ Prod.fst ⁻¹' cellSet s t A := ⟨eq.mpr hmem,hA⟩
        have he := jumpLaplaceWeight_eq hc R f hf i hi.1
        have hn := weightedJumpLoss_nonneg (V:=V) (ω:=ω) R f hf i hi.2
        have htail := cellLoss_nonneg (V:=V) (ω:=ω) (s:=s) (t:=t) R f hf l (fun j hj => (ht j hj).2)
        simp only [generalPay,List.map_cons,List.sum_cons,cellMark,indicator_of_mem hcell] at *
        rw [he,← ENNReal.ofReal_mul (Real.exp_pos _).le,hind]
        change ENNReal.ofReal (weightedJumpLoss (fun a => V a ω) R f i) + _ = _
        simp only [cellLoss,List.filter_cons,decide_eq_true hmem,if_true,List.map_cons,List.sum_cons]
        exact (ENNReal.ofReal_add hn htail).symm
      · have hcell : ((i.s.toNNReal,ω),i.y,i.z) ∉ Prod.fst ⁻¹' cellSet s t A :=
          fun he => hmem (eq.mp he.1)
        simp only [generalPay,List.map_cons,List.sum_cons,cellMark,indicator_of_notMem hcell,zero_add] at *
        rw [hind]
        simp [cellLoss,hmem]
  · rw [indicator_of_notMem hA]
    unfold generalPay
    have he : (fun i : Hit => cellMark V s t A R f ((i.s.toNNReal,ω),i.y,i.z)) = fun _ => 0 := by
      funext i
      exact indicator_of_notMem (fun h : ((i.s.toNNReal,ω),i.y,i.z) ∈ Prod.fst ⁻¹' cellSet s t A => hA h.2) _
    rw [he]
    simp

variable {α : ℝ} {v : Paths.Field Ω} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}

def physicalCell (V : Paths.Process Ω) (s t : ℝ≥0) (R : ℝ) (f : ℝ →ᵇ ℝ)
    (ν : Measure (ℝ × ℝ)) (ω : Ω) : ℝ :=
  ∫ p in slab s t, Real.exp (-weightedPre (fun a => V a ω) R f p.1) *
      Mild.heat f (R-p.1) p.2 ∂ν

theorem physicalCell_nonneg (R : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (ν : Measure (ℝ × ℝ)) (ω : Ω) : 0 ≤ physicalCell V s t R f ν ω :=
  integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (G04.Dual.Forward.heat_nn f hf _ _)

theorem cellDrift_read (R : ℝ) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hc : IsCadlag (fun a => V a ω)) [IsFiniteMeasure (occ α v σ T ω)] :
    (∫⁻ p, cellDrift V s t A R f (ω,p) ∂occ α v σ T ω) =
      A.indicator (fun ω => ENNReal.ofReal (physicalCell V s t R f (occ α v σ T ω) ω)) ω := by
  classical
  let ν := occ α v σ T ω
  let g : ℝ × ℝ → ℝ := fun p => Real.exp (-weightedPre (fun a => V a ω) R f p.1) *
      Mild.heat f (R-p.1) p.2
  have hg : Measurable g :=
    ((weightedPre_meas _ hc R f).comp measurable_fst).neg.exp.mul (heat_test_meas R f)
  have hgn (p : ℝ × ℝ) : 0 ≤ g p :=
    mul_nonneg (Real.exp_pos _).le (G04.Dual.Forward.heat_nn f hf _ _)
  have hi : Integrable g ν := by
    apply Integrable.of_bound hg.aestronglyMeasurable ‖f‖
    filter_upwards with p
    unfold g
    rw [norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul (weightedPre_bounded _ R f hf p.1)
      (Mild.heat_bound f _ _) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  by_cases hA : ω ∈ A
  · rw [indicator_of_mem hA]
    change _ = ENNReal.ofReal (∫ p in slab s t, g p ∂ν)
    rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hgn),
      ← lintegral_indicator (slab_meas s t)]
    apply lintegral_congr_ae
    filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ω] with p hp
    have hp0 : 0 ≤ p.1 := hp.1.le
    have hpcoe := Real.coe_toNNReal _ hp0
    have eq : p.1.toNNReal ∈ Ioc s t ↔ p ∈ slab s t := by
      simp only [slab,mem_prod,mem_Ioc,mem_univ,and_true]
      rw [← NNReal.coe_lt_coe,← NNReal.coe_le_coe,hpcoe]
    by_cases hpst : p ∈ slab s t
    · have hmem : (p.1.toNNReal,ω) ∈ cellSet s t A := ⟨eq.mpr hpst,hA⟩
      have hpre : 0 ≤ weightedPre (fun a => V a ω) R f p.1 := weightedPair_nonneg _ _ hf _ _
      simp only [cellDrift,cellWeight,indicator_of_mem hmem,indicator_of_mem hpst,
        weightedLeft_eq hc R f p.1,max_eq_left hpre,cellHeat,hpcoe,g]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    · have hmem : (p.1.toNNReal,ω) ∉ cellSet s t A := fun he => hpst (eq.mp he.1)
      simp only [cellDrift,cellWeight,indicator_of_notMem hmem,indicator_of_notMem hpst,zero_mul]
  · rw [indicator_of_notMem hA]
    have he : (fun p => cellDrift V s t A R f (ω,p)) = fun _ => 0 := by
      funext p
      have hn : (p.1.toNNReal,ω) ∉ cellSet s t A := fun he => hA he.2
      simp [cellDrift,cellWeight,indicator_of_notMem hn]
    rw [he,lintegral_zero]

end G04.Dual.Weights
#print axioms G04.Dual.Weights.cellLoss_nonneg
#print axioms G04.Dual.Weights.cellMark_pay
#print axioms G04.Dual.Weights.cellDrift_read
