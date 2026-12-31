import Unified.Local16.StrongProjection

/- A countable code of densities on actual windows. On the measurable
support of regularized paths this is a Borel embedding of the path
space. The full path, including the initial time, is reconstructed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
namespace Unified.Local16.Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
local instance DensityCode_nonempty : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩

open ClockRoot
attribute [local irreducible] scan readCost
open scoped Unified.Conv
abbrev SheetSpace (n : ℕ) := Lp ℝ 2 (Clock.spaceTime n)

local instance sheet_second (n : ℕ) : SecondCountableTopology (SheetSpace n) := by
  letI : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  letI : MeasureTheory.IsSeparable (Clock.spaceTime n) := by unfold Clock.spaceTime; infer_instance
  exact Lp.SecondCountableTopology

def radiusRead (n : ℕ) (x : Cad) (y : SheetSpace n) :=
  eLpNorm (scan x - ⇑y) 2 (Clock.spaceTime n)

theorem radiusRead_meas (n : ℕ) (y : SheetSpace n) : Measurable (fun x => radiusRead n x y) := by
  have hs : Measurable (fun z : Cad × ℝ × ℝ => scan z.1 z.2) := scan_meas
  have hy : Measurable (fun z : Cad × ℝ × ℝ => y z.2) := (Lp.stronglyMeasurable y).measurable.comp measurable_snd
  have hm : Measurable (fun z : Cad × ℝ × ℝ => scan z.1 z.2 - y z.2) := hs.sub hy
  have h (x : Cad) : radiusRead n x y =
      (∫⁻ z, ‖scan x z - y z‖ₑ ^ (2:ℝ) ∂Clock.spaceTime n) ^ (1/(2:ℝ)) := by
    have he : Measurable (scan x - ⇑y) := hm.comp (measurable_prodMk_left (x:=x))
    simp only [radiusRead,eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num) he.aestronglyMeasurable,
      ENNReal.toReal_ofNat,Pi.sub_apply]
  simp_rw [h]
  letI : SFinite (Clock.spaceTime n) := by unfold Clock.spaceTime; infer_instance
  exact ((hm.eNorm.pow_const (2:ℝ)).lintegral_prod_right' (ν:=Clock.spaceTime n)).pow_const _

def energyPaths : Set Cad := {x | Valid x ∧ ∀ n : ℕ, MemLp (scan x) 2 (Clock.spaceTime n)}

theorem energyPaths_meas : MeasurableSet energyPaths := by
  unfold energyPaths
  rw [ofPred_and]
  refine valid_meas.inter ?_
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  have he (x : Cad) : radiusRead n x 0 = eLpNorm (scan x) 2 (Clock.spaceTime n) := by
    unfold radiusRead
    apply eLpNorm_congr_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (Clock.spaceTime n)] with z hz
    have hz' : ((0 : SheetSpace n) : (ℝ × ℝ) → ℝ) z = 0 := hz
    simp only [Pi.sub_apply,hz',sub_zero]
  have hm := radiusRead_meas n 0
  simp_rw [he] at hm
  simp_rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2:ℝ≥0∞) ≠ 0)]
  exact measurableSet_lt hm measurable_const

def densityCode (x : Cad) (i : ℕ × ℕ) :=
  radiusRead i.1 x (denseSeq (SheetSpace i.1) i.2)

theorem densityCode_meas : Measurable densityCode :=
  measurable_pi_iff.mpr fun _ => radiusRead_meas _ _

theorem read_toLp {n : ℕ} {x : Cad} (h : MemLp (scan x) 2 (Clock.spaceTime n))
    (y : SheetSpace n) : edist (h.toLp (scan x)) y = radiusRead n x y := by
  rw [Lp.edist_def]
  exact eLpNorm_congr_ae (h.coeFn_toLp.sub (.refl _ _))

theorem densityCode_inj : InjOn densityCode energyPaths := by
  classical
  intro x hx y hy he
  apply readCost_ext
  intro n
  have hx' := hx.2 n
  have hy' := hy.2 n
  let X := hx'.toLp (scan x)
  let Y := hy'.toLp (scan y)
  have hh : (fun z : SheetSpace n => edist X z) = (fun z => edist Y z) := by
    apply (denseRange_denseSeq (SheetSpace n)).equalizer
      (continuous_const.edist continuous_id) (continuous_const.edist continuous_id)
    funext k
    exact (read_toLp hx' _).trans ((congrFun he (n,k)).trans (read_toLp hy' _).symm)
  have hxy : X = Y := edist_eq_zero.mp ((congrFun hh Y).trans (edist_self _))
  rw [readCost,if_pos ⟨hx.1,hy.1⟩]
  apply (eLpNorm_eq_zero_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mpr
  have h : scan x =ᵐ[Clock.spaceTime n] scan y :=
    hx'.coeFn_toLp.symm.trans ((show (⇑X) =ᵐ[Clock.spaceTime n] (⇑Y) by rw [hxy]).trans
      hy'.coeFn_toLp)
  filter_upwards [h] with z hz using sub_eq_zero.mpr hz

theorem decode_exists : ∃ g : ((ℕ × ℕ) → ℝ≥0∞) → Cad, Measurable g ∧
    ∀ x ∈ energyPaths, g (densityCode x) = x := by
  letI : StandardBorelSpace energyPaths := energyPaths_meas.standardBorel
  have hi : Function.Injective (fun x : energyPaths => densityCode x.val) :=
    fun x y h => Subtype.ext (densityCode_inj x.property y.property h)
  have hm := (densityCode_meas.comp measurable_subtypeVal).measurableEmbedding hi
  obtain ⟨g,hg,he⟩ := hm.exists_measurable_extend measurable_subtypeVal (fun _ => inferInstance)
  exact ⟨g,hg,fun x hx => congrFun he ⟨x,hx⟩⟩

theorem radius_read_bound {n : ℕ} (x z : Cad) (y : SheetSpace n) :
    radiusRead n x y ≤ radiusRead n z y + readCost n x z := by
  classical
  by_cases h : Valid x ∧ Valid z
  · rw [readCost,if_pos h,radiusRead,radiusRead,
      show scan x - ⇑y = (scan z - ⇑y) + (scan x - scan z) by abel]
    exact eLpNorm_add_le (by norm_num)
  · simp [readCost,h]

theorem code_limit {x : Cad} {z : ℕ → Cad} {n : ℕ}
    (h : Tendsto (fun k => readCost n x (z k)) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun k => densityCode (z k) (n,j)) atTop (𝓝 (densityCode x (n,j))) := by
  classical
  let y := denseSeq (SheetSpace n) j
  have hl := ENNReal.Tendsto.sub (tendsto_const_nhds (x:=radiusRead n x y)) h
    (Or.inr ENNReal.zero_ne_top)
  have hu := (tendsto_const_nhds (x:=radiusRead n x y)).add h
  rw [tsub_zero] at hl
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun k => tsub_le_iff_right.mpr (radius_read_bound x (z k) y)) ?_
  intro k
  have hh : readCost n x (z k) = readCost n (z k) x := by
    by_cases hx : Valid x <;> by_cases hz : Valid (z k) <;>
      simp [readCost,hx,hz,eLpNorm_sub_comm (scan x) (scan (z k))]
  change radiusRead n (z k) y ≤ radiusRead n x y + readCost n x (z k)
  rw [hh]
  exact radius_read_bound _ _ _

end Unified.Local16.Strong

#check @Unified.Local16.Strong.radiusRead_meas
#print axioms Unified.Local16.Strong.radiusRead_meas
#check @Unified.Local16.Strong.energyPaths_meas
#print axioms Unified.Local16.Strong.energyPaths_meas
#check @Unified.Local16.Strong.densityCode_meas
#print axioms Unified.Local16.Strong.densityCode_meas
#check @Unified.Local16.Strong.read_toLp
#print axioms Unified.Local16.Strong.read_toLp
#check @Unified.Local16.Strong.densityCode_inj
#print axioms Unified.Local16.Strong.densityCode_inj
#check @Unified.Local16.Strong.decode_exists
#print axioms Unified.Local16.Strong.decode_exists
#check @Unified.Local16.Strong.radius_read_bound
#print axioms Unified.Local16.Strong.radius_read_bound
#check @Unified.Local16.Strong.code_limit
#print axioms Unified.Local16.Strong.code_limit
