import DS5GatePathOrder09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16 Unified.Local16.Strong
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
open DotCM DotCM.Canon DotCM.Mix
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv Topology RealInnerProductSpace
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3800000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ ξ : ℝ} {u v : Paths.Field Ω}
    {X Y : Paths.Process Ω} {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData} {g : Ω → State}

open SHEUnified.Group19

def freezeAt (X : Paths.Process Ω) : Paths.Process Ω :=
  fun t => X (min t 1)
def inc (X Y : Paths.Process Ω) := gapState (freezeAt Y) (freezeAt X)

theorem freeze_adapted (hx : Adapted G X) : Adapted G (freezeAt X) :=
  fun t => (hx (min t 1)).mono (G.mono (min_le_left t 1)) le_rfl

theorem inc_split (l : Shift.RandomPaths P G 2 g X u)
    (r : Shift.RandomPaths P G 2 g Y v)
    (ho : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (Y t z).toMeasure) :
    Adapted G (inc X Y) ∧ (∀ᵐ z ∂P, Continuous (fun t => inc X Y t z)) ∧
    (∀ᵐ z ∂P, inc X Y 0 z = 0) ∧
    (∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), Y t z = X t z + inc X Y t z) := by
  have ord : ∀ᵐ z ∂P, ∀ t, (freezeAt X t z).toMeasure ≤ (freezeAt Y t z).toMeasure :=
    ho.mono fun _ h t => h _ (min_le_right t 1)
  have eq : ∀ᵐ z ∂P, ∀ t, freezeAt Y t z = freezeAt X t z + inc X Y t z := by
    filter_upwards [ord] with z hz t
    rw [add_comm]
    exact FiniteMeasure.toMeasure_injective (Measure.sub_add_cancel_of_le (hz t)).symm
  refine ⟨gap_adapted (freeze_adapted r.adapted) (freeze_adapted l.adapted) ord,?_,?_,?_⟩
  · filter_upwards [l.gaussian rfl,r.gaussian rfl,eq] with z hx hy e
    have ht : Continuous (fun t : ℝ≥0 => min t 1) := continuous_id.min continuous_const
    exact gap_continuous (hy.comp ht) (hx.comp ht) e
  · filter_upwards [eq,l.initial,r.initial] with z e h₁ h₂
    have h := e 0
    simp only [freezeAt,min_eq_left (show (0:ℝ≥0) ≤ 1 from zero_le_one),h₁,h₂] at h
    exact gap_cancel (h.symm.trans (add_zero _).symm)
  filter_upwards [eq] with z e t ht
  simpa only [freezeAt,min_eq_left ht] using e t

theorem inc_left (l : Shift.RandomPaths P G 2 g X u)
    (r : Shift.RandomPaths P G 2 g Y v)
    (ho : ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (Y t z).toMeasure) :
    ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) 1)),
      (Function.leftLim (fun t => inc X Y t p.1) p.2.toNNReal).toMeasure =
        Paths.densityMeasure (gapDensity v u p.2.toNNReal p.1) := by
  obtain ⟨_,hc,_,split⟩ := inc_split l r ho
  have le : P.prod (volume.restrict (Ioc (0:ℝ) 1)) ≤ P.prod (volume.restrict (Ioi 0)) :=
    Measure.prod_mono le_rfl (Measure.restrict_mono_set _ Ioc_subset_Ioi_self)
  filter_upwards [l.leftDensity.filter_mono (ae_mono le),r.leftDensity.filter_mono (ae_mono le),
    Measure.quasiMeasurePreserving_fst.ae (l.gaussian rfl),
    Measure.quasiMeasurePreserving_fst.ae (r.gaussian rfl),
    Measure.quasiMeasurePreserving_fst.ae hc,Measure.quasiMeasurePreserving_fst.ae split,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p a b x y d e ht
  have : (𝓝[<] p.2.toNNReal).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,Real.toNNReal_pos.mpr ht.1⟩
  have h : Function.leftLim (fun t => Y t p.1) p.2.toNNReal =
      Function.leftLim (fun t => X t p.1) p.2.toNNReal +
      Function.leftLim (fun t => inc X Y t p.1) p.2.toNNReal := by
    rw [leftLim_eq_of_tendsto ((y.tendsto _).mono_left nhdsWithin_le_nhds),
      leftLim_eq_of_tendsto ((x.tendsto _).mono_left nhdsWithin_le_nhds),
      leftLim_eq_of_tendsto ((d.tendsto _).mono_left nhdsWithin_le_nhds)]
    exact e _ (Real.toNNReal_le_iff_le_coe.mpr (by simpa using ht.2))
  exact (gap_density_split (gap_section r.predictable _ _) (gap_section l.predictable _ _) h b a).1

theorem inc_amplitude (hp : 0 < ξ) (hg : 0 ≤ γ) (hl : γ ≤ 1) {s : ℝ≥0} {z : Ω} {y : ℝ}
    (h : u s z y ≤ v s z y) :
    |gap (whole hp) γ u v s z y| ≤ (gapDensity v u s z y : ℝ)^γ := by
  have hle := NNReal.coe_le_coe.mpr h
  have hn (x : ℝ≥0) : 0 ≤ ((x:ℝ)+ξ)^γ - ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow hp.le (le_add_of_nonneg_left x.coe_nonneg) hg)
  simp only [gap,diff,SHEClosed.Actual.amplitude,DotCM.Mix.whole,Fixed.scheme,mem_univ,ite_true,Real.coe_toNNReal _ (hn _),
    sub_sub_sub_cancel_right,gapDensity,NNReal.coe_sub h]
  have h₀ := Real.rpow_add_le_add_rpow (sub_nonneg.mpr hle)
    (add_nonneg (u s z y).coe_nonneg hp.le) hg hl
  rw [← add_assoc,sub_add_cancel] at h₀
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow
    (add_nonneg (u s z y).coe_nonneg hp.le) (add_le_add_left hle _) hg))]
  exact sub_le_iff_le_add.mpr h₀

#print axioms freeze_adapted
#print axioms inc_split
#print axioms inc_left
#print axioms inc_amplitude
end DS5.Gate09
