import Unified.DotTakeover.ManyLogWindowsUpper
import Unified.DotTakeover.OccupationLiteralOriginal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.ManyLogProjection
open Unified.ManyLog (Data Windows Pair Sampling)
open Unified.DotTakeover.SampleUpper
open Unified.DotTakeover.Occupation
open Unified.DotTakeover.JointSampling
open Unified.DotTakeover.EarlyWindow (sampleTimes sampleCenters favorable)
open SHEG14.FirstHit (PaperGrid meshSize)
open Unified.Local16.Window05 (k massPower)
universe u
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
set_option maxHeartbeats 1800000

def manyOccPost {α γ : ℝ} (d : Data α γ) (w : Windows) (p : Pair.{u} α γ)
    (i : ℕ) (t x : ℝ) (H : ℕ→Set p.Ω) :=
  let I := fun j=>w.E p i t x ∩ w.G d p i j t x
  ∫ ω, postHitReal (w.J d i) (fun j=>I j∩H j) I
    (fun j=>p.piBall (w.time d i j t) x (w.R*w.r i/4)) ω ∂p.Q

def manyOccFirst {α γ : ℝ} (d : Data α γ) (w : Windows) (p : Pair.{u} α γ)
    (i : ℕ) (t x : ℝ) (H : ℕ→Set p.Ω) :=
  let I := fun j=>w.E p i t x ∩ w.G d p i j t x
  ∫ ω, firstWeightReal (w.J d i) (fun j=>I j∩H j) (fun j=>w.W d p i j t x) ω ∂p.Q

theorem time_all {α γ : ℝ} (d : Data α γ) (w : Windows) (i j : ℕ) (t : ℝ)
    (ht : t∈sampleTimes) :
    (w.time d i j t).toNNReal =
      sampleTime (v0 (_root_.Unified.ManyLog.h i) (w.u i) t)
        ((grid d w i).Δ (massPower α γ)) j := by
  obtain ⟨_,_,_,_,hd,_⟩ := grid_scalars d w i
  have hh : _root_.Unified.ManyLog.h i≤1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have ht0 : 0≤t-_root_.Unified.ManyLog.h i := by linarith [ht.1]
  have hv0 : 0≤t-_root_.Unified.ManyLog.h i+2*w.u i := by linarith [w.u_pos i]
  have htime : 0≤w.time d i j t := by
    unfold Windows.time Windows.s₁ Windows.s₀
    positivity [ht0,w.u_pos i,w.step_positive d i]
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ htime]
  unfold sampleTime v0
  push_cast
  rw [Real.coe_toNNReal _ hv0,hd]
  unfold Windows.time Windows.s₁ Windows.s₀
  ring

theorem occ_time {α γ : ℝ} (d : Data α γ) (w : Windows)
    (i j : ℕ) (t : ℝ) (ht : t∈sampleTimes) :
    paperOccTime ({grid d w i with t:=t.toNNReal}) α γ j = (w.time d i j t).toNNReal := by
  obtain ⟨hh,hq,_,_,_,_⟩ := grid_scalars d w i
  have ht0 : 0≤t := by linarith [ht.1]
  unfold paperOccTime
  change sampleTime (v0 (meshSize i) ((grid d w i).q:ℝ) (t.toNNReal:ℝ))
    ((grid d w i).Δ (massPower α γ)) j = _
  rw [hh,hq,Real.coe_toNNReal _ ht0]
  exact (time_all d w i j t ht).symm

theorem same_occ_event {α γ : ℝ} (d : Data α γ) (w : Windows) (p : Pair.{u} α γ)
    (i j : ℕ) (t x : ℝ) (ht : t∈sampleTimes) :
    paperOccEvent p.Y ({grid d w i with t:=t.toNNReal}) α γ w.H w.c₀ w.C₀ w.C₁ w.R x j =
      w.E p i t x ∩ w.G d p i j t x := by
  obtain ⟨hh,hq,_,_,_,_⟩ := grid_scalars d w i
  have ht0 : 0≤t := by linarith [ht.1]
  unfold paperOccEvent
  change earlySet p.Y (meshSize i) ((grid d w i).q:ℝ) (k α γ) w.H w.c₀ w.C₀ (t.toNNReal:ℝ) x ∩
    goodSet p.Y (meshSize i) ((grid d w i).q:ℝ) (k α γ) d.b w.C₁ w.R
      ((grid d w i).Δ (massPower α γ)) (t.toNNReal:ℝ) x j = _
  rw [hh,hq,Real.coe_toNNReal _ ht0]
  have hs : (w.s₁ i t).toNNReal = s1 (_root_.Unified.ManyLog.h i) (w.u i) t := rfl
  have hv := time_all d w i j t ht
  have hm : w.massUnit α γ i=(w.u i)^(k α γ+1/2) := rfl
  have hη : w.η d i=(w.u i)^d.b := rfl
  congr 1
  · ext ω
    simp only [Windows.E,_root_.Unified.ManyLog.Ordinary.lowerAt,mem_setOf_eq,hs,heat_reader,ball_reader,
      hm,Windows.r,earlySet,favorable,obs]
    rfl
  · ext ω
    simp only [Windows.G,_root_.Unified.ManyLog.Ordinary.lowerAt,mem_setOf_eq,hv,heat_reader,ball_reader,
      hη,Windows.r,goodSet]
    rfl

theorem same_occ_readers {α γ : ℝ} (d : Data α γ) (w : Windows) (p : Pair.{u} α γ)
    (i : ℕ) (t x : ℝ) (ht : t∈sampleTimes) (H : ℕ→Set p.Ω) :
    paperOccPost p.Q p.X p.Y ({grid d w i with t:=t.toNNReal}) α γ w.H w.c₀ w.C₀ w.C₁ w.R x H =
      manyOccPost d w p i t x H ∧
    paperOccFirst p.Q p.X p.Y ({grid d w i with t:=t.toNNReal}) α γ w.H w.c₀ w.C₀ w.C₁ w.R x H =
      manyOccFirst d w p i t x H := by
  let g : PaperGrid := {grid d w i with t:=t.toNNReal}
  obtain ⟨_,hq,_,_,_,hJ⟩ := grid_scalars d w i
  have hJ' : g.J (massPower α γ)=w.J d i := hJ
  have hq' : (g.q:ℝ)=w.u i := hq
  have hI : paperOccEvent p.Y g α γ w.H w.c₀ w.C₀ w.C₁ w.R x =
      (fun j=>w.E p i t x∩w.G d p i j t x) := funext fun j=>same_occ_event d w p i j t x ht
  have hQP : p.Q≪p.P := withDensity_absolutelyContinuous _ _
  have ho := (_root_.Unified.ManyLog.Ordinary.strong_order p.coef d.admissible p.upper p.lower).filter_mono hQP.ae_le
  constructor
  · unfold paperOccPost manyOccPost
    change (∫ ω, postHitReal (g.J (massPower α γ))
      (fun j=>paperOccEvent p.Y g α γ w.H w.c₀ w.C₀ w.C₁ w.R x j∩H j)
      (paperOccEvent p.Y g α γ w.H w.c₀ w.C₀ w.C₁ w.R x)
      (fun j ω=>(piMass p.X p.Y (paperOccTime g α γ j) (Metric.ball x (w.R*Real.sqrt g.q/4)) ω).toReal) ω ∂p.Q) = _
    rw [hI,hJ']
    apply integral_congr_ae
    filter_upwards [ho] with ω hω
    unfold postHitReal
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    split
    · by_cases hm : ω∈firstSlice (fun j=>w.E p i t x∩w.G d p i j t x∩H j) j ∩ (w.E p i t x∩w.G d p i l t x)
      · rw [indicator_of_mem hm,indicator_of_mem hm]
        change (piMass p.X p.Y (paperOccTime g α γ l) (Metric.ball x (w.R*Real.sqrt g.q/4)) ω).toReal =
          p.piBall (w.time d i l t) x (w.R*w.r i/4) ω
        have htime : paperOccTime g α γ l=(w.time d i l t).toNNReal := occ_time d w i l t ht
        rw [htime,hq',← pi_reader_value p _ _ _ ω (hω _)]
        rfl
      · rw [indicator_of_notMem hm,indicator_of_notMem hm]
    · rfl
  · unfold paperOccFirst manyOccFirst
    change (∫ ω, firstWeightReal (g.J (massPower α γ))
      (fun j=>paperOccEvent p.Y g α γ w.H w.c₀ w.C₀ w.C₁ w.R x j∩H j)
      (fun j ω=>(piMass p.X p.Y (paperOccTime g α γ j) (Metric.ball x (w.R*Real.sqrt g.q/2)) ω).toReal) ω ∂p.Q) = _
    rw [hI,hJ']
    apply integral_congr_ae
    filter_upwards [ho] with ω hω
    unfold firstWeightReal
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hm : ω∈firstSlice (fun j=>w.E p i t x∩w.G d p i j t x∩H j) j
    · rw [indicator_of_mem hm,indicator_of_mem hm]
      change (piMass p.X p.Y (paperOccTime g α γ j) (Metric.ball x (w.R*Real.sqrt g.q/2)) ω).toReal =
        p.piBall (w.time d i j t) x (w.R*w.r i/2) ω
      have htime : paperOccTime g α γ j=(w.time d i j t).toNNReal := occ_time d w i j t ht
      rw [htime,hq',← pi_reader_value p _ _ _ ω (hω _)]
      rfl
    · rw [indicator_of_notMem hm,indicator_of_notMem hm]

theorem selected_same_pair_occupation {α γ : ℝ} (d : Data α γ) (w : Windows)
    (p : ℕ→Pair.{u} α γ) {K : ℕ→ℝ} (sample : Sampling d p K)
    (short : SelectedShortRate d.admissible p w.D.toNNReal d.b w.R) :
    ∃ C : ℝ, 1≤C ∧
      ∀ (i : ℕ) (hi : 2 ≤ i) (hJ : 0 < w.J d i) (M : ℝ) (hM : 0 < M),
        ∃ ε : ℕ→ℝ, (∀ n, 0≤ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ t∈sampleTimes, ∀ x : ℝ, |x|≤2 →
          ∀ H : ℕ→Set (p n).Ω,
            (∀ j, MeasurableSet[(p n).F ((w.time d i j t).toNNReal)] (H j)) →
            manyOccPost d w (p n) i t x H ≤
              (1+Real.exp (w.C₁+1)*C)*(1+Real.log (w.J d i))*manyOccFirst d w (p n) i t x H+
              Real.exp (w.C₁+1)*tailConstant (admissible_massPower_ge_one d.admissible) d.b_pos.le hM*(w.u i)^M+ε n := by
  letI spaces : ∀ n, MeasurableSpace (p n).Ω := fun n => (p n).space
  letI probs : ∀ n, IsProbabilityMeasure (p n).P := fun n => (p n).prob
  letI comps : ∀ n, (p n).F.IsComplete (p n).P := fun n => (p n).complete
  letI rights : ∀ n, (p n).F.IsRightContinuous := fun n => (p n).rc
  obtain ⟨C,hC,e,he,he0,hed,hs1,hs2⟩ := selected_short_readers d.admissible p w.D.toNNReal short
  refine ⟨C,hC,?_⟩
  intro i hi hJ M hM
  let g := grid d w i
  obtain ⟨_,hq,_,_,_,hJ'⟩ := grid_scalars d w i
  have hj : 0<g.J (massPower α γ) := by rw [show g.J (massPower α γ)=w.J d i from hJ']; exact hJ
  have ho (n : ℕ) := _root_.Unified.ManyLog.Ordinary.strong_order (p n).coef d.admissible (p n).upper (p n).lower
  obtain ⟨ε,heε,heε0,hocc⟩ := occupation_literal_original d.admissible
    (fun n=>(p n).upper) (fun n=>(p n).lower) ho (fun n=>(p n).m_pos)
    (fun n=>(p n).initial_mass) sample.mass sample.diverges sample.low
    g hi (D_large4 w) hj d.b_pos w.H w.c₀ w.C₀ w.C₁ w.R C M
    (by linarith [w.H_large]) w.C₁_pos.le w.R_large (zero_le_one.trans hC) hM e he hed (hs1 i)
  refine ⟨ε,heε,heε0,?_⟩
  filter_upwards [hocc] with n hn
  intro t ht x hx H hH
  have ht0 : 0≤t := by linarith [ht.1]
  have ht₁ : (5/4:ℝ≥0)≤t.toNNReal := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ ht0]; norm_num; exact ht.1
  have ht₂ : t.toNNReal≤(3/2:ℝ≥0) := by
    rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ ht0]; norm_num; exact ht.2
  have hH' : ∀ j, MeasurableSet[(p n).F (paperOccTime ({g with t:=t.toNNReal}) α γ j)] (H j) := by
    intro j
    rw [occ_time d w i j t ht]
    exact hH j
  have h := hn t.toNNReal ht₁ ht₂ x hx H hH'
  obtain ⟨hp,hf⟩ := same_occ_readers d w (p n) i t x ht H
  have h' : paperOccPost (p n).Q (p n).X (p n).Y ({grid d w i with t:=t.toNNReal}) α γ w.H w.c₀ w.C₀ w.C₁ w.R x H ≤
      (1+Real.exp (w.C₁+1)*C)*(1+Real.log ((grid d w i).J (massPower α γ)))*
        paperOccFirst (p n).Q (p n).X (p n).Y ({grid d w i with t:=t.toNNReal}) α γ w.H w.c₀ w.C₀ w.C₁ w.R x H+
      Real.exp (w.C₁+1)*tailConstant (admissible_massPower_ge_one d.admissible) d.b_pos.le hM*((grid d w i).q:ℝ)^M+ε n := h
  rw [hp,hf,hJ',hq] at h'
  exact h' 

end Unified.DotTakeover.ManyLogProjection
#print axioms Unified.DotTakeover.ManyLogProjection.same_occ_readers
#print axioms Unified.DotTakeover.ManyLogProjection.selected_same_pair_occupation

