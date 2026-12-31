import DS5GateMild09
import Actual.MeasureOrder
import Unified.Local16.GapMeasure
import Unified.DotTakeover.Survival.G19CGap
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

open SHEClosed.Actual.Tight.Series (measure_order_closed)
open SHEUnified.Group19

theorem compare_clock (W : WhiteNoise P G) (a : Fixed 2)
    (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v)
    (lin : Linear W a γ u v) :
    ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
        u p.1.toNNReal z p.2 ≤ v p.1.toNNReal z p.2 := by
  have mul := coeff_multiplier a hγ hl hu hv
  have force : ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime 1, 0 ≤ forcing a.ξ γ v z p :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => indicator_nonneg (fun _ _ => le_max_right _ _) _
  have ha : ValidDomain none := by intro I eq; cases eq
  have ht : ∀ᵐ z ∂P, proper 1 none (zeroAtoms G) z :=
    ae_of_all _ fun _ i => Fin.elim0 i
  have hμ : ∀ᵐ _z ∂P, ∀ᵐ y ∂(0 : FiniteMeasure ℝ).toMeasure, y ∈ spatialDomain none :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => mem_univ _
  have nonneg := (gaussian_linear_positive W ha mul lin.1 force
    (μ:=fun _ => 0) measurable_const hμ ht lin.2).1
  filter_upwards [nonneg] with z hz
  filter_upwards [hz] with p hp
  change 0 ≤ (spatialDomain none).indicator (diff u v p.1.toNNReal z) p.2 at hp
  rw [indicator_of_mem (show p.2 ∈ spatialDomain none from mem_univ _)] at hp
  exact NNReal.coe_le_coe.mp (sub_nonneg.mp hp)

theorem closed_unit (A : Set ℝ) (hc : IsClosed A)
    (ha : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1), s ∈ A) : Icc 0 1 ⊆ A := by
  rw [← closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]
  apply closure_minimal _ hc
  intro s hs
  by_contra h
  let B := Ioo (0:ℝ) 1 ∩ Aᶜ
  have pos := (isOpen_Ioo.inter hc.isOpen_compl).measure_pos volume
    (show B.Nonempty from ⟨s,hs,h⟩)
  obtain ⟨x,hx,hx'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae pos.ne'
    (ae_restrict_of_ae_restrict_of_subset (show B ⊆ Ioc 0 1 from
      fun _ h => ⟨h.1.1,h.1.2.le⟩) ha)
  exact hx.2 hx'

theorem path_order (l : Shift.RandomPaths P G 2 g X u)
    (r : Shift.RandomPaths P G 2 g Y v)
    (ord : ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime 1, u p.1.toNNReal z p.2 ≤ v p.1.toNNReal z p.2) :
    ∀ᵐ z ∂P, ∀ t ≤ (1 : ℝ≥0), (X t z).toMeasure ≤ (Y t z).toMeasure := by
  filter_upwards [ord,l.gaussian rfl,r.gaussian rfl,Measure.ae_ae_of_ae_prod l.leftDensity,
    Measure.ae_ae_of_ae_prod r.leftDensity] with z h hx hy hl hr
  have hc := measure_order_closed.preimage
    ((hx.comp continuous_real_toNNReal).prodMk (hy.comp continuous_real_toNNReal))
  have ho : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) 1),
      (X s.toNNReal z).toMeasure ≤ (Y s.toNNReal z).toMeasure := by
    rw [Clock.spaceTime,NNReal.coe_one] at h
    filter_upwards [Measure.ae_ae_of_ae_prod h,ae_restrict_of_ae (Mild.current_eq_left hx.isCadlag),
      ae_restrict_of_ae (Mild.current_eq_left hy.isCadlag),
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hl,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hr] with s hs ex ey ux vy
    change X s.toNNReal z = _ at ex
    change Y s.toNNReal z = _ at ey
    rw [ex,ey,ux,vy]
    exact withDensity_mono (hs.mono fun y hh => ENNReal.coe_le_coe.mpr hh)
  intro t ht
  have m := closed_unit _ hc ho (show (t:ℝ) ∈ Icc (0:ℝ) 1 from ⟨t.2,by exact_mod_cast ht⟩)
  change (X (t:ℝ).toNNReal z).toMeasure ≤ (Y (t:ℝ).toNNReal z).toMeasure at m
  simpa using m

theorem actual_order (W : WhiteNoise P G) (hp : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (rep : RepresentsFamily (WhiteLaw.{0} (whole hp).regular γ) ρ K f) (hg : Measurable[G 0] g) :
    let X := lowerPath W f g
    let Y := upperPath W f g
    (∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime 1,
        leftDensity X p.1.toNNReal z p.2 ≤ leftDensity Y p.1.toNNReal z p.2) ∧
    ∀ᵐ z ∂P, ∀ t ≤ (1:ℝ≥0), (X t z).toMeasure ≤ (Y t z).toMeasure := by
  obtain ⟨l,r,_⟩ := actual_weak W hp hγ rep hg
  have hn := (admissible hγ).pos.le
  have hs := actual_scalar W hp hγ.1 hγ.2 rep hg
  have he := actual_raw W hp hγ rep hg
  have lin := raw_mild W (whole hp) hn hγ.2.le l.predictable r.predictable hs he
  have ho := compare_clock W (whole hp) hn hγ.2.le l.predictable r.predictable ⟨hs,lin⟩
  exact ⟨ho,path_order l r ho⟩

#print axioms compare_clock
#print axioms closed_unit
#print axioms path_order
#print axioms actual_order
end DS5.Gate09
