import Unified.Theory10.BandPair

/-! Passage from all scalar projections to the identity on every deterministic
prefix. The common forcing need not be measurable off the observed strip. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}

namespace BandClosure

def domain (S : ℝ≥0) : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioc (0:ℝ) (S:ℝ)

theorem domain_meas (S : ℝ≥0) : MeasurableSet (domain S) :=
  measurable_fst measurableSet_Ioc

def cutSpace (S : ℝ≥0) (x : Space) : Space := restrictL2 (domain_meas S) x

theorem cut_ae (S : ℝ≥0) (x : Space) :
    ⇑(cutSpace S x) =ᵐ[volume] (domain S).indicator x :=
  restrictL2_ae (domain_meas S) _

theorem cut_inner (S : ℝ≥0) (x y : Space) :
    ⟪cutSpace S x,y⟫ = ⟪x,cutSpace S y⟫ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_ae S x,cut_ae S y] with p hx hy
  rw [hx,hy]
  by_cases h : p ∈ domain S
  · rw [indicator_of_mem h,indicator_of_mem h]
  rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_left,inner_zero_right]

theorem slice_norm (hp : PredictableField F u) (S : ℝ≥0) (ω : Ω) :
    eLpNorm ((domain S).indicator (slice u ω)) 2 volume =
      eLpNorm (vecTest u ω) 2 (box S univ) := by
  have h : Measurable (vecTest u ω) := (vec_meas (H := u) hp).comp measurable_prodMk_left
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (domain_meas S).nullMeasurableSet,
    domain,← spaceTime_eq,norm_energy hp,← power_eq hp,power,
    ← lp_sq h.aestronglyMeasurable,← ENNReal.rpow_natCast_mul]
  norm_num

omit [IsProbabilityMeasure P] in
theorem lift_exists (hp : PredictableField F u) (hf : Square P T univ u) (hS : S ≤ T) :
    ∃ Y : Ω → Space, ∀ᵐ ω ∂P,
      ⇑(Y ω) =ᵐ[volume] (domain S).indicator (slice u ω) := by
  classical
  let f := fun ω => (domain S).indicator (slice u ω)
  refine ⟨fun ω => if h : MemLp (f ω) 2 volume then h.toLp _ else 0,?_⟩
  filter_upwards [hf] with ω hw
  have h : MemLp (f ω) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
    unfold f
    rw [slice_norm hp]
    exact (hw.mono_measure (box_mono hS univ)).eLpNorm_lt_top
  rw [dite_eq_left h]
  exact h.coeFn_toLp

omit [IsProbabilityMeasure P] in
theorem lift_sub {X Y : Ω → Space} (hp : PredictableField F u) (hq : PredictableField F v)
    (hf : Square P T univ u) (hg : Square P T univ v) (hS : S ≤ T)
    (hx : ∀ᵐ ω ∂P, ⇑(X ω) =ᵐ[volume] (domain S).indicator (slice u ω))
    (hy : ∀ᵐ ω ∂P, ⇑(Y ω) =ᵐ[volume] (domain S).indicator (slice v ω)) :
    ∀ᵐ ω ∂P, ‖X ω - Y ω‖ ≤ lpNorm (vecTest u ω - vecTest v ω) 2 (box T univ) := by
  filter_upwards [hx,hy,hf,hg] with ω h1 h2 h3 h4
  have h : ⇑(X ω - Y ω) =ᵐ[volume] (domain S).indicator (slice (u-v) ω) := by
    filter_upwards [h1,h2,Lp.coeFn_sub (X ω) (Y ω)] with p hX hY he
    rw [he,Pi.sub_apply,hX,hY]
    by_cases hm : p ∈ domain S
    · rw [indicator_of_mem hm,indicator_of_mem hm,indicator_of_mem hm]
      rfl
    simp [hm]
  rw [Lp.norm_def,eLpNorm_congr_ae h,slice_norm (sub_pred hp hq)]
  exact ENNReal.toReal_mono (h3.sub h4).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ (box_mono hS univ))

omit m in
theorem cut_forcing {ω : Ω} {Y Z : Space}
    (hy : ⇑Y =ᵐ[volume] (domain S).indicator (slice u ω))
    (he : ∀ᵐ p ∂Clock.spaceTime S, slice u ω p = G ω p + Z p) :
    ⇑(Y - cutSpace S Z) =ᵐ[volume] (domain S).indicator (G ω) := by
  rw [spaceTime_eq] at he
  filter_upwards [hy,Lp.coeFn_sub Y (cutSpace S Z),cut_ae S Z,
    (ae_restrict_iff' (domain_meas S)).mp he] with p h1 h2 h3 h4
  rw [h2,Pi.sub_apply,h1,h3]
  by_cases hm : p ∈ domain S
  · rw [indicator_of_mem hm,indicator_of_mem hm,indicator_of_mem hm,h4 hm,add_sub_cancel_right]
  simp [hm]

omit [IsProbabilityMeasure P] in
theorem weak_read {Y : ℕ → Ω → Space} {Z : Ω → Space}
    (hS : S ≤ T) (hh : FieldLimit F P T H u)
    (hy : ∀ j, ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, slice (H j) ω p = G ω p + Y j ω p)
    (hw : ∀ x : Space, TendstoInMeasure P (fun j ω => ⟪x,Y j ω⟫) atTop (fun ω => ⟪x,Z ω⟫)) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S, slice u ω p = G ω p + Z ω p := by
  choose W hW using fun j => lift_exists (hh.pred j) (hh.sq j) hS
  obtain ⟨V,hV⟩ := lift_exists hh.target hh.finite hS
  let R := fun ω => W 0 ω - cutSpace S (Y 0 ω)
  have hr : ∀ᵐ ω ∂P, ⇑(R ω) =ᵐ[volume] (domain S).indicator (G ω) := by
    filter_upwards [hW 0,hy 0] with ω h1 h2 using cut_forcing h1 h2
  have he (j : ℕ) : ∀ᵐ ω ∂P, W j ω - R ω = cutSpace S (Y j ω) := by
    filter_upwards [hW j,hy j,hr] with ω h1 h2 h3
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp (Lp.ext ((cut_forcing h1 h2).trans h3.symm))
  have hd (j : ℕ) := lift_sub (hh.pred j) hh.target (hh.sq j) hh.finite hS (hW j) hV
  obtain ⟨k,hk,hl⟩ := hh.gap.exists_seq_tendsto_ae
  have hv : ∀ᵐ ω ∂P, Tendsto (fun j => W (k j) ω) atTop (𝓝 (V ω)) := by
    filter_upwards [hl,ae_all_iff.mpr hd] with ω h1 h2
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun _ => norm_nonneg _) fun j => h2 (k j))
  have hc (x : Space) : ∀ᵐ ω ∂P, ⟪x,V ω - R ω⟫ = ⟪x,cutSpace S (Z ω)⟫ := by
    obtain ⟨l,hl',ht⟩ := ((hw (cutSpace S x)).comp hk.tendsto_atTop).exists_seq_tendsto_ae
    filter_upwards [hv,ht,ae_all_iff.mpr he] with ω h1 h2 h3
    rw [← cut_inner]
    have h4 := (h1.comp hl'.tendsto_atTop).sub (tendsto_const_nhds (x := R ω))
    apply tendsto_nhds_unique ((tendsto_const_nhds (x := x)).inner h4)
    refine h2.congr' (Eventually.of_forall fun j => ?_)
    exact (cut_inner S x (Y (k (l j)) ω)).trans
      (congrArg (fun z : Space => ⟪x,z⟫) (h3 (k (l j))).symm)
  filter_upwards [hV,hr,ae_all_iff.mpr fun i => hc (Conv.basis i)] with ω h1 h2 h3
  have heq : V ω - R ω = cutSpace S (Z ω) := by
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,h3]
  have h4 := Lp.coeFn_sub (V ω) (R ω)
  rw [heq] at h4
  rw [spaceTime_eq]
  filter_upwards [ae_restrict_of_ae h1,ae_restrict_of_ae h2,ae_restrict_of_ae h4,
    ae_restrict_of_ae (cut_ae S (Z ω)),ae_restrict_mem (domain_meas S)] with p h5 h6 h7 h8 hm
  change p ∈ domain S at hm
  rw [Pi.sub_apply,h5,h6,h8,indicator_of_mem hm,indicator_of_mem hm,indicator_of_mem hm] at h7
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp h7.symm

end BandClosure
end Unified.Theory11

#print axioms Unified.Theory11.BandClosure.weak_read
