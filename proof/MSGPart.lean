import MSGKernel

/- The retained signed difference is an actual nonnegative submeasure
   of the endpoint gap. This gives integrability with no extra moment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open Local17.Physical (powerIndex)
universe w
variable {α γ : ℝ}
variable (d : ManyLog.Data α γ) (W : ManyLog.Windows) (p : ManyLog.Pair.{w} α γ)
    (i l : ℕ) (t x : ℝ)

theorem subincrement {D : Type} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]
    {N : p.Ω → D} {f : State × D → State}
    (r : Cut p.P ρ p.X p.Y (W.s₁ i t).toNNReal (W.time d i l t).toNNReal N f) :
    ∃ sub : p.Ω → State,
      (∀ᵐ ω ∂p.P, (sub ω).toMeasure ≤ (p.gap (W.time d i l t) ω).toMeasure) ∧
      Integrable (W.part d p i l t x sub) p.P ∧
      Integrable (fun ω => ∫ z, kernel d W i x f
        (past p.X p.Y (W.s₁ i t).toNNReal ω,z) ∂ρ) p.P ∧
      (∫ ω, ∫ z, kernel d W i x f (past p.X p.Y (W.s₁ i t).toNNReal ω,z) ∂ρ ∂p.P) =
        ∫ ω, W.part d p i l t x sub ω ∂p.P := by
  let s := (W.s₁ i t).toNNReal
  let v := (W.time d i l t).toNNReal
  let B := ball x (W.r i)
  have mb : MeasurableSet B := measurableSet_Ioo
  let a := past p.X p.Y s
  let I := fun ω => f (intermediate B (a ω),N ω)
  let sub := fun ω => delta (I ω) (p.Y v ω)
  let g := fun ω => kernel d W i x f (a ω,N ω)
  have mg : Measurable g := (measurable_kernel d W i x r.read).comp (r.mpast.prodMk r.noise)
  have lo := compare_measures r measurable_snd (meas_mid mb)
    ((p.order_all d.admissible).mono fun ω h => (mid_bounds B (a ω) (h s)).1)
  have hi := compare_measures r (meas_mid mb) measurable_fst
    ((p.order_all d.admissible).mono fun ω h => (mid_bounds B (a ω) (h s)).2)
  have both : ∀ᵐ ω ∂p.P, (sub ω).toMeasure ≤ (p.gap (W.time d i l t) ω).toMeasure ∧
      g ω = W.part d p i l t x sub ω := by
    filter_upwards [lo,hi,r.lower,r.upper,p.order_all d.admissible] with ω h₁ h₂ yl xu ho
    have lb : (p.Y v ω).toMeasure ≤ (I ω).toMeasure := by rw [yl]; exact h₁
    have ub : (I ω).toMeasure ≤ (p.X v ω).toMeasure := by rw [xu]; exact h₂
    refine ⟨Measure.sub_le_of_le_add (ub.trans_eq (delta_eq (ho v))),?_⟩
    have ly : f ((a ω).2,N ω) = p.Y v ω := yl.symm
    change (retained α γ W i x).indicator
      (fun q => pay d W i x (f (intermediate B q,N ω),f (q.2,N ω))) (a ω) = _
    by_cases hk : ω ∈ W.keep p i t x
    · have hk' : a ω ∈ retained α γ W i x := hk
      rw [indicator_of_mem hk',ly]
      change pay d W i x (I ω,p.Y v ω) = _
      unfold pay ManyLog.Windows.part
      dsimp only
      by_cases hh : ω ∈ W.G d p i l t x
      · have hh' : p.Y v ω ∈ accept d W i x := hh
        rw [indicator_of_mem hh',indicator_of_mem (show ω ∈ W.keep p i t x ∩
          W.G d p i l t x from ⟨hk,hh⟩)]
        exact diff_eq lb _
      · have hh' : p.Y v ω ∉ accept d W i x := hh
        rw [indicator_of_notMem hh',indicator_of_notMem
          (show ω ∉ W.keep p i t x ∩ W.G d p i l t x from fun q => hh q.2)]
    · have hk' : a ω ∉ retained α γ W i x := hk
      unfold ManyLog.Windows.part
      rw [indicator_of_notMem hk',indicator_of_notMem
        (show ω ∉ W.keep p i t x ∩ W.G d p i l t x from fun q => hk q.1)]
  have ig : Integrable g p.P := by
    refine (p.raw_int d.admissible (W.time d i l t) x (W.R*W.r i/4)).mono'
      mg.aestronglyMeasurable ?_
    filter_upwards [both] with ω hω
    rw [hω.2]
    unfold ManyLog.Windows.part
    by_cases hh : ω ∈ W.keep p i t x ∩ W.G d p i l t x
    · rw [indicator_of_mem hh,Real.norm_of_nonneg (by exact measureReal_nonneg)]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (hω.1 _)
    rw [indicator_of_notMem hh,norm_zero]
    exact measureReal_nonneg
  have eq : g =ᵐ[p.P] W.part d p i l t x sub := both.mono fun _ h => h.2
  obtain ⟨integral,law⟩ := read_integral r (measurable_kernel d W i x r.read) ig
  exact ⟨sub,both.mono (fun _ h => h.1),ig.congr eq,integral,law.trans (integral_congr_ae eq)⟩

end Unified.ManySamples
