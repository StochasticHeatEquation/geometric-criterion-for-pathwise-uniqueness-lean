import CMStableSymmetry

/-! Select the actual Borel low branch by time s+h on the joint array.
This fixes the one-sided version on records with no eligible point. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}

open Unified.Local17.Zoom.Jump (markUnit)
open DotCM.Cells
open scoped symmDiff

variable (a) in
def beforeLow (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) : Set (Measure Point) :=
  {ν | ∃ p, first (actualBand a s hh x hc) p ν ∧ rank a c (p.2.2 / markUnit a h) < 1/2}

variable (a) in
theorem beforeLow_meas (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) : MeasurableSet (beforeLow a s hh x hc) := by
  let S := {p : Point | rank a c (p.2.2 / markUnit a h) < 1/2}
  have ms : MeasurableSet S := measurableSet_lt ((rank_meas a c).comp (measurable_snd.snd.div_const _))
    measurable_const
  let B := actualBand a s hh x hc
  have e : beforeLow a s hh x hc = {ν | chosen B ν S = 1} := by
    ext ν
    constructor
    · rintro ⟨p,hp,hr⟩
      change chosen B ν S = 1
      rw [chosen_single B hp,Measure.dirac_apply_of_mem (show p ∈ S from hr)]
    · intro h
      change chosen B ν S = 1 at h
      by_cases hx : ∃ p, first B p ν
      · obtain ⟨p,hp⟩ := hx
        refine ⟨p,hp,?_⟩
        by_contra hn
        rw [chosen_single B hp,Measure.dirac_apply' _ ms,
          indicator_of_notMem (show p ∉ S from hn)] at h
        exact zero_ne_one h
      · simp [chosen_none B hx] at h
  rw [e]
  exact measurableSet_eq_fun ((Measure.measurable_coe ms).comp (chosen_meas B)) measurable_const


theorem low_seen (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {ν : Measure Point} (ht : ν (actualBand a s hh x hc).carrier ≠ ∞) :
    ν ∈ beforeLow a s hh x hc ↔ oldMarks (s+h) ν ∈ beforeLow a s hh x hc := by
  let B := actualBand a s hh x hc
  constructor
  · rintro ⟨p,hp,hr⟩
    have hx : p.1 ∈ calendar s h := hp.2.1.1
    exact ⟨p,(first_seen B ht (s+h)).mpr ⟨hp,hx.2.trans (add_le_add le_rfl
      (div_le_self (by positivity) (by norm_num)))⟩,hr⟩
  · rintro ⟨p,hp,hr⟩
    exact ⟨p,((first_seen B ht (s+h)).mp hp).1,hr⟩

theorem low_array (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    ∃ L : Set MarkedData, MeasurableSet[markPast D (s+h)] L ∧
      ∀ᵐ ω ∂P, fullArray D .all ω ∈ L ↔ D.N ω ∈ beforeLow a s hh x hc := by
  obtain ⟨L,ml,e⟩ := array_event D (beforeLow_meas a s hh x hc)
  let B := beforeLow a s hh x hc
  let S := fullArray D .all ⁻¹' L
  let J := (fun ω => oldMarks (s+h) (D.N ω)) ⁻¹' B
  have mj : MeasurableSet[Couple.jumpPast D (s+h)] J :=
    counts_seen D (s+h) (beforeLow_meas a s hh x hc)
  have he : S =ᵐ[P] J := by
    filter_upwards [e,Unified.Theory11.Insertion.window_finite D (actualBand a s hh x hc)]
      with ω hω ht
    exact (show D.N ω ∈ B ↔ ω ∈ S from hω).symm.trans (low_seen s hh x hc ht)
  have me : MeasurableSet[Couple.jumpPast D (s+h)] S := by
    rw [← symmDiff_symmDiff_cancel_left J S]
    exact mj.symmDiff (Couple.jumpPast_null D (s+h) ((measure_symmDiff_eq_zero_iff (μ:=P)).mpr he.symm))
  exact ⟨L,⟨ml,me⟩,e.mono fun _ h => (show _ ↔ _ from h).symm⟩

end DotCM.Gate
#check @DotCM.Gate.beforeLow_meas
#print axioms DotCM.Gate.beforeLow_meas
#check @DotCM.Gate.low_seen
#print axioms DotCM.Gate.low_seen
#check @DotCM.Gate.low_array
#print axioms DotCM.Gate.low_array
