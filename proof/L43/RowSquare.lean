import L43.Rows

/-! Transport both pathwise integrals to the real clock and retain their
spatial representatives without a uniform-in-omega bound. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.White43
open Unified Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2 Unified.Theory10.Window
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 130000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {T t : ℝ≥0}
    {O O' : Option (ℝ × ℝ)} {hO : ValidDomain O} {I : ℝ × ℝ}
    {L M : ℝ} {c b u v : ScalarField Ω} {f g : ℝ → ℝ}
    {ξ ν : Ω → FiniteMeasure ℝ} {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ}
    {n j : ℕ} {B : Inserts F n} {B' : Inserts F j}
    {Z : (ℝ → ℝ) → Ω → ℝ} {σ : Ω → ℝ≥0}
variable [F.IsComplete P] [F.IsRightContinuous]
open scoped AnyRank.Stability
open OrderChain.Rank (H)
open AnyRank.Caps (asRow asRow_meas)
open Unified.DotTakeover.L44 (Emission noneInserted duration)
variable {q r : Emission Ω} {a : Ω → ℝ → H} {y : Ω → Plane → ℝ}


def plane (q : Emission Ω) (ω : Ω) (p : Plane) := q (ω,p.1.toNNReal,p.2)

def SquareSource (P : Measure Ω) (T : ℝ≥0) (q : Emission Ω) :=
  ∀ᵐ ω ∂P, MemLp (fun p => q (ω,p)) 2 (box T univ)

def Carries (P : Measure Ω) (T : ℝ≥0) (O : Option (ℝ × ℝ)) (q : Emission Ω) :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂box T univ, p.2 ∉ spatialDomain O → q (ω,p) = 0

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem plane_meas (hq : Density F P T q) (ω : Ω) : Measurable (plane q ω) :=
  hq.meas.comp (measurable_const.prodMk
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))

omit [IsProbabilityMeasure P] in
theorem plane_square (h : SquareSource P T q) :
    ∀ᵐ ω ∂P, MemLp (plane q ω) 2 (Clock.spaceTime T) := by
  filter_upwards [h] with ω hw
  rw [← Unified.Local20.Cap.map_box,Unified.Local20.Cap.embedding.memLp_map_measure_iff]
  simpa only [Function.comp_def,plane,Unified.Local20.Cap.embed,Prod.map,Real.toNNReal_coe,id_eq] using! hw

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem plane_mass (hq : Density F P T q) :
    ∀ᵐ ω ∂P, Integrable (plane q ω) (Clock.spaceTime T) := by
  filter_upwards [hq.mass] with ω hw
  rw [← Unified.Local20.Cap.map_box,Unified.Local20.Cap.embedding.integrable_map_iff]
  simpa only [Function.comp_def,plane,Unified.Local20.Cap.embed,Prod.map,Real.toNNReal_coe,id_eq] using! hw

theorem to_plane {E : ℝ≥0 × ℝ → Prop} (h : ∀ᵐ p ∂box T univ, E p) :
    ∀ᵐ p ∂Clock.spaceTime T, E (p.1.toNNReal,p.2) := by
  rw [← Unified.Local20.Cap.map_box,Unified.Local20.Cap.embedding.ae_map_iff]
  simpa only [Unified.Local20.Cap.embed,Prod.map,Real.toNNReal_coe,id_eq] using! h

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem rows_eq (hq : Density F P T q) (hs : SquareSource P T q) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ⇑(rows q ω s) =ᵐ[volume] fun z => plane q ω (s,z) := by
  filter_upwards [plane_square hs] with ω hw
  have hm := plane_meas hq ω
  have ha := hm.eNorm.pow_const (2:ℕ)
  have hf := ENNReal.pow_ne_top (n:=2) hw.eLpNorm_lt_top.ne
  rw [lp_sq hm.aestronglyMeasurable,Clock.spaceTime,lintegral_prod _ ha.aemeasurable] at hf
  filter_upwards [ae_lt_top ha.lintegral_prod_right' hf] with s ht
  have hr : Measurable (fun z => plane q ω (s,z)) := hm.comp (measurable_const.prodMk measurable_id)
  have h : MemLp (fun z => plane q ω (s,z)) 2 volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hr.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat] using ht
  change MemLp (fun z => q (ω,s.toNNReal,z)) 2 volume at h
  unfold rows asRow
  rw [dite_eq_left h]
  exact h.coeFn_toLp


theorem row_mem {g : ℝ → H} {p : Plane → ℝ} (hm : Measurable p)
    (hv : Measurable g) (hw : MemLp p 2 (Clock.spaceTime T))
    (he : ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ⇑(g s) =ᵐ[volume] fun z => p (s,z)) :
    MemLp g 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))) := by
  suffices h : eLpNorm (g) 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))) ^ 2 =
      eLpNorm (p) 2 (Clock.spaceTime T) ^ 2 by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hv.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat,ENNReal.rpow_ofNat]
    rw [← lp_sq hv.aestronglyMeasurable,h]
    exact lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top hw.eLpNorm_lt_top.ne)
  rw [lp_sq hv.aestronglyMeasurable,lp_sq hm.aestronglyMeasurable,Clock.spaceTime,
    lintegral_prod _ (hm.eNorm.pow_const (2:ℕ)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with s h
  rw [Lp.eNorm_def,lp_sq (Lp.aestronglyMeasurable _)]
  exact lintegral_congr_ae (h.mono fun z hz => by dsimp only; rw [hz])

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem rows_square (hq : Density F P T q) (hs : SquareSource P T q) :
    AnyRank.Caps.Density P T (rows q) := by
  unfold AnyRank.Caps.Density
  apply ((plane_square hs).and (rows_eq hq hs)).mono
  intro ω h
  have hv : Measurable (rows q ω) := by
    have h' := (joint_rows hq).comp (show Measurable (fun s : ℝ => (ω,s)) from
      measurable_const.prodMk measurable_id)
    exact h'
  exact ⟨hv,row_mem (T:=T) (g:=rows q ω) (p:=plane q ω) (plane_meas hq ω) hv h.1 h.2⟩

end Unified.Theory11.White43
#print axioms Unified.Theory11.White43.rows_square
