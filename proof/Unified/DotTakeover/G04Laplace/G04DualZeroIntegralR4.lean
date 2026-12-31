import Unified.DotTakeover.G04Laplace.G04DualZeroR2
import Unified.DotTakeover.G04Laplace.G04DualFixedActualR1
import Unified.DotTakeover.G04Laplace.G04HeatOccZeroR2
import Unified.DotTakeover.G04Laplace.G04RawDensityPowerR4
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {V : Paths.Process E} {v : Paths.Field E} {η σ : E → WithTop ℝ≥0}
    {R T : ℝ≥0} {B : Set Ω} {α γ ε L C q K : ℝ} {b : Branch}
    {μ : Iterate.Space} {ν₀ : FiniteMeasure ℝ} {J : E → List Hit} [G.IsRightContinuous]

theorem zeroLag_succ_lt_one (n : ℕ) : zeroLag (n+1) < 1 := by
  unfold zeroLag
  have he : (1:ℝ) < ((n+1:ℕ):ℝ)+1 := by exact_mod_cast (show 1 < n+1+1 by omega)
  have hi : (((n+1:ℕ):ℝ)+1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ he
  nlinarith [inv_nonneg.mpr (show 0 ≤ ((n+1:ℕ):ℝ)+1 by positivity)]

def fixedDualMeas (P : Measure Ω) (B : Set Ω) (X : Paths.Process Ω) (V : Paths.Process E)
    (R T : ℝ≥0) (b : Branch) (ε δ : ℝ) (z : E × (ℝ × ℝ)) : ℝ≥0∞ :=
  liminf (fun n => gridDualRead P B X V R T b ε δ n z.1 z.2) atTop

theorem fixedDualMeas_meas (hX : Adapted F X) (hV : Adapted G V) (he : 0 < ε) (δ : ℝ) :
    Measurable (fixedDualMeas P B X V R T b ε δ) :=
  Measurable.liminf (fun n => gridDualRead_meas hX hV he n)

def zeroDualPhysical (P : Measure Ω) (Q : Measure E) (B : Set Ω)
    (u : Paths.Field Ω) (v : Paths.Field E) (σ : E → WithTop ℝ≥0)
    (R T : ℝ≥0) (b : Branch) (α ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ ζ, ∫⁻ p, zeroDualRead P B u ((R:ℝ)-p.1).toNNReal (fun x => (v p.1.toNNReal ζ x:ℝ)) b ε p.2
    ∂occ α v σ T ζ ∂Q

theorem actual_dual_zeroLag (path : Paths.PathData P F α ν₀ X u)
    (raw : Raw Q G μ V v η J α γ b ε L C T) (hT : 0 < T) (hTR : T < R)
    (hq : b.index < q) (hqα : q < α) (hK : 0 ≤ K) (hB : MeasurableSet B)
    (hmom : ∀ᵐ p ∂(volume.restrict (Icc (((R-T:ℝ≥0):ℝ)) (R:ℝ))).prod volume,
      (∫⁻ ω, (u p.1.toNNReal ω p.2:ℝ≥0∞)^q ∂P) ≤ ENNReal.ofReal K)
    (hsm : ∀ t : ℝ≥0, t ∈ Icc (R-T) R → ∀ δ : ℝ, δ ∈ Ioc (0:ℝ) 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X t ω) δ x)^q ∂P) ≤ ENNReal.ofReal K) :
    let σ := first η T α v C
    Tendsto (fun n => ∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε (zeroLag n) ζ p ∂occ α v σ T ζ ∂Q) atTop
      (𝓝 (zeroDualPhysical P Q B u v σ R T b α ε)) := by
  intro σ
  have hj := zero_le_one.trans (branch_index_one_le b)
  have hq1 := (branch_index_one_le b).trans hq.le
  have hq2 := hqα.le.trans raw.alpha.2
  have hcap (ζ : E) : occ α v σ T ζ univ ≤ ENNReal.ofReal C :=
    first_cap (η:=η) (T:=T) (v:=v) (B:=C) (zero_lt_one.trans raw.alpha.1).le ζ
  have hf (ζ : E) : IsFiniteMeasure (occ α v σ T ζ) :=
    ⟨(hcap ζ).trans_lt ENNReal.ofReal_lt_top⟩
  let f (n : ℕ) := fixedDualMeas P B X V R T b ε (zeroLag (n+1))
  let g (z : E × (ℝ × ℝ)) := zeroDualRead P B u ((R:ℝ)-z.2.1).toNNReal
    (fun x => (v z.2.1.toNNReal z.1 x:ℝ)) b ε z.2.2
  have hm := occFinite_meas raw.predictable raw.stopped.stopping hf
  have he (n : ℕ) : ∀ᵐ ζ ∂Q, ∀ᵐ p ∂occ α v σ T ζ,
      f n (ζ,p) = fixedDualRead P B X V R b ε (zeroLag (n+1)) ζ p := by
    filter_upwards [raw.paths] with ζ hz
    filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ,reflected_jump_null path.adapted path.cadlag hTR ζ] with p hp hjump
    have hp' : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := ⟨hp.1,hp.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩
    exact (gridDual_point_limit path.adapted path.cadlag hz hT hTR (zeroLag_pos _) (zeroLag_succ_lt_one n)
      raw.eps.1 hj hq hq2 hK hB hsm p hp' hjump).liminf_eq
  have hfmeas (n : ℕ) : Measurable (f n) := fixedDualMeas_meas path.adapted raw.adapted raw.eps.1 _
  have htime := reflected_current_density path hTR
  have hlim : ∀ᵐ ζ ∂Q, ∀ᵐ p ∂occ α v σ T ζ,
      Tendsto (fun n => f n (ζ,p)) atTop (𝓝 (g (ζ,p))) := by
    filter_upwards [ae_all_iff.mpr he,raw_occ_density_power raw] with ζ heζ hdζ
    have ht := (CompareBound.occupation_ac (α:=α) (v:=v) (σ:=σ) (T:=T) ζ).ae_le
      ((Measure.quasiMeasurePreserving_fst (μ:=volume.restrict (Ioc (0:ℝ) (T:ℝ))) (ν:=(volume:Measure ℝ))).ae htime)
    filter_upwards [ae_all_iff.mpr heζ,hdζ,ht,reflected_heat_occ_zeroLag path hTR ζ,
      reflected_moment_occ path.predictable hTR.le (hj.trans hq.le) hmom ζ,
      occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ] with p he' hd ht' hheat hmom' hp
    let s := ((R:ℝ)-p.1).toNNReal
    have hp' : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := ⟨hp.1,hp.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩
    have hmem : s ∈ Icc (R-T) R := by
      have hs : 0 ≤ (R:ℝ)-p.1 := sub_nonneg.mpr (hp'.2.trans (NNReal.coe_le_coe.mpr hTR.le))
      constructor
      · rw [← NNReal.coe_le_coe,NNReal.coe_sub hTR.le,show (s:ℝ) = (R:ℝ)-p.1 from Real.coe_toNNReal _ hs]
        linarith [hp'.2]
      · exact Real.toNNReal_le_iff_le_coe.mpr (sub_le_self _ hp'.1.le)
    have hg : Measurable (fun x => (v p.1.toNNReal ζ x:ℝ)) :=
      (physical_field_meas raw.predictable ζ).comp measurable_prodMk_left
    have h := actualDualRead_zeroLag (B:=B) path.adapted path.predictable ht' _ _ hg hd.2.1
      (fun _ => NNReal.coe_nonneg _) hd.1 raw.eps.1 hj hq hq1 hq2 hK hmom'.1 p.2 hmom'.2
      (fun n => hsm s hmem (zeroLag n) ⟨zeroLag_pos n,zeroLag_le_one n⟩ p.2) hheat
    have hh : Tendsto (fun n => fixedDualRead P B X V R b ε (zeroLag (n+1)) ζ p) atTop (𝓝 (g (ζ,p))) :=
      (tendsto_add_atTop_iff_nat 1).mpr h
    exact hh.congr (fun n => (he' n).symm)
  have hb : ∀ᶠ n in atTop, ∀ᵐ ζ ∂Q, ∀ᵐ p ∂occ α v σ T ζ, f n (ζ,p) ≤ ENNReal.ofReal (1+K) := by
    apply Eventually.of_forall
    intro n
    filter_upwards [he n] with ζ heζ
    filter_upwards [heζ,occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ] with p he' hp
    let s := ((R:ℝ)-p.1).toNNReal
    have hp' : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := ⟨hp.1,hp.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩
    have hmem : s ∈ Icc (R-T) R := by
      constructor
      · apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_sub hTR.le,Real.coe_toNNReal _ (sub_nonneg.mpr (hp'.2.trans (NNReal.coe_le_coe.mpr hTR.le)))]
        linarith [hp'.2]
      · exact Real.toNNReal_le_iff_le_coe.mpr (sub_le_self _ hp'.1.le)
    rw [he',fixedDualRead]
    exact physical_symbol_mean_bound raw.eps.1 hj hq hq2 hK _ _ ((path.adapted _).mono (F.le _) le_rfl) _ _
      (hsm s hmem _ ⟨zeroLag_pos _,zeroLag_le_one _⟩ _)
  have h := finiteKernel_dominated_limit (occFinite α v σ T hf) hm ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (ae_of_all _ hcap) hfmeas hb hlim
  have he' (n : ℕ) : (∫⁻ ζ, ∫⁻ p, f n (ζ,p) ∂occ α v σ T ζ ∂Q) =
      ∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε (zeroLag (n+1)) ζ p ∂occ α v σ T ζ ∂Q :=
    lintegral_congr_ae ((he n).mono fun ζ hζ => lintegral_congr_ae hζ)
  change Tendsto (fun n => ∫⁻ ζ, ∫⁻ p, f n (ζ,p) ∂occ α v σ T ζ ∂Q) atTop
    (𝓝 (zeroDualPhysical P Q B u v σ R T b α ε)) at h
  simp_rw [he'] at h
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h

end G04.Dual.Grid
#print axioms G04.Dual.Grid.zeroLag_succ_lt_one
#print axioms G04.Dual.Grid.fixedDualMeas_meas
#print axioms G04.Dual.Grid.actual_dual_zeroLag
