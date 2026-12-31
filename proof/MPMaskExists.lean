import MPCutLimit
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP.Shared
open OrderChain.Rank (H)
open Refinement Refinement.Cross
open AnyRank.MP
set_option maxHeartbeats 1200000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable {W : Driver P F R} {σ : Ω → ℝ≥0}
  {c k : Fin R.width → Time P} {v : Ω → H}

lemma cut_random {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (x y : ℕ → Random P) (z w : Random P) (r : ℝ)
    (hc : ∀ n, ∀ᵐ ω ∂P, Cut (x n ω) (y n ω) r (σ ω) (ε n))
    (hk : ∀ᵐ ω ∂P, w ω = if r ≤ (σ ω:ℝ) then z ω else 0)
    (hy : Tendsto y atTop (𝓝 z)) : Tendsto x atTop (𝓝 w) := by
  let X := fun n => x n - w
  let Y := fun n => y n - w
  let Z := z - w
  have hp : ∀ᵐ ω ∂P, (∀ n, ‖X n ω‖ ≤ ‖Y n ω‖) ∧
      Tendsto (fun n => loss (X n ω) (Y n ω - Z ω)) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hc,hk,ae_all_iff.mpr fun n => Lp.coeFn_sub (x n) w,
      ae_all_iff.mpr fun n => Lp.coeFn_sub (y n) w,Lp.coeFn_sub z w] with ω hu h₁ h₂ h₃ h₄
    unfold X Y Z
    simp only [h₂,h₃,h₄,Pi.sub_apply]
    exact cut_point he (fun n => x n ω) (fun n => y n ω) (z ω) (w ω) r (σ ω) hu h₁
  have hl := lift_loss X Y Z (hp.mono fun _ h => h.1) (hp.mono fun _ h => h.2)
  have hY : Tendsto (fun n => ‖Y n-Z‖^2) atTop (𝓝 0) := by
    simpa [Y,Z] using (((hy.sub_const w).sub_const (z-w)).norm.pow 2)
  have hi := hl.add (hY.const_mul 2)
  rw [mul_zero,add_zero] at hi
  have hX : Tendsto (fun n => ‖X n‖^2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi (fun _ => sq_nonneg _)
      (fun _ => sub_le_iff_le_add.mp (le_max_left _ _))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [X,dist_eq_norm] using hX.sqrt


variable (σ) (hσ : IsStoppingTime F (fun ω => (σ ω : WithTop ℝ≥0)))
include hσ in
lemma mask_exists {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (x y : ℕ → Time P) (z : Time P)
    (hc : ∀ n, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, Cut (x n r ω) (y n r ω) r (σ ω) (ε n))
    (hy : Tendsto y atTop (𝓝 z)) :
    ∃ w : Time P, (∀ᵐ r ∂volume, ∀ᵐ ω ∂P, w r ω = if r ≤ (σ ω:ℝ) then z r ω else 0) ∧
      Tendsto x atTop (𝓝 w) := by
  have ms (r : ℝ) : MeasurableSet {ω | r ≤ (σ ω:ℝ)} := by
    have eq : {ω | r ≤ (σ ω:ℝ)} =
        {ω | (r.toNNReal : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)} := by
      ext ω
      change r ≤ (σ ω:ℝ) ↔ (r.toNNReal : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0)
      rw [WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe]
    rw [eq]
    exact F.le _ _ (hσ.measurableSet_ge r.toNNReal)
  let hm := fun r => (Lp.memLp (z r)).indicator (ms r).nullMeasurableSet
  let u : ℝ → Random P := fun r => (hm r).toLp _
  have hu (r : ℝ) : ∀ᵐ ω ∂P, u r ω = if r ≤ (σ ω:ℝ) then z r ω else 0 := by
    filter_upwards [(hm r).coeFn_toLp] with ω hw
    change (hm r).toLp _ ω = _
    rw [hw]
    simp [indicator]
  obtain ⟨a,ha,he'⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
  have mu : AEStronglyMeasurable u volume := by
    apply aestronglyMeasurable_of_tendsto_ae atTop (fun n => (Lp.memLp (x (a n))).aestronglyMeasurable)
    filter_upwards [he',ae_all_iff.mpr hc] with r hr h'
    exact cut_random (he.comp ha.tendsto_atTop) (fun n => x (a n) r) (fun n => y (a n) r)
      (z r) (u r) r (fun n => h' (a n)) (hu r) hr
  have mem : MemLp u 2 volume := by
    apply (Lp.memLp z).of_le mu
    filter_upwards with r
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu r] with ω hw
    rw [hw]
    split <;> simp
  have hw : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, mem.toLp u r ω = if r ≤ (σ ω:ℝ) then z r ω else 0 := by
    filter_upwards [mem.coeFn_toLp] with r hr
    rw [hr]
    exact hu r
  exact ⟨_,hw,cut_limit he x y z _ hc hw hy⟩

#print axioms mask_exists
end AnyRank.MP.Shared
