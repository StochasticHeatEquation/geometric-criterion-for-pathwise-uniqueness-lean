/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/Actual/Local.lean. -/
import Unified.Local17.PinActualEmission
open MeasureTheory Set Filter SheTheorem Unified
open scoped ENNReal NNReal Topology
noncomputable section
namespace G17Closed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0}

def extend (τ : Ω → WithTop ℝ≥0) (d : ℝ≥0) (ω : Ω) :=
  if τ ω < d then τ ω else ⊤

theorem extend_stop (hτ : IsStoppingTime F τ) (d : ℝ≥0) : IsStoppingTime F (extend τ d) := by
  intro t
  by_cases ht : t < d
  · have he : {ω | extend τ d ω ≤ t} = {ω | τ ω ≤ t} := by
      ext ω
      simp only [mem_ofPred_eq,extend]
      split_ifs with h
      · rfl
      · simp only [WithTop.not_top_le_coe,not_le.mpr ((WithTop.coe_lt_coe.mpr ht).trans_le (le_of_not_gt h))]
    rw [he]
    exact hτ t
  have he : {ω | extend τ d ω ≤ t} = {ω | τ ω < d} := by
    ext ω
    simp only [mem_ofPred_eq,extend]
    split_ifs with h
    · simp only [h,h.le.trans (WithTop.coe_le_coe.mpr (le_of_not_gt ht))]
    simp only [h,WithTop.not_top_le_coe]
  rw [he]
  exact F.mono (le_of_not_gt ht) _ (hτ.measurableSet_lt d)

variable [F.IsRightContinuous] [F.IsComplete P]

theorem white_local (W : WhiteNoise P F) {H K : ℝ≥0 → Ω → ℝ → ℝ}
    (h : PredictableField F H) (k : PredictableField F K)
    (hl : LocallySquareIntegrable P H) (kl : LocallySquareIntegrable P K)
    (hτ : IsStoppingTime F τ) (he : ∀ (s : ℝ≥0) ω y, 0 < s → (s : WithTop ℝ≥0) ≤ τ ω →
      H s ω y = K s ω y) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, (T : WithTop ℝ≥0) ≤ τ ω →
      localIntegral W h hl T ω = localIntegral W k kl T ω := by
  let σ := fun n => τ ⊓ energyStop H n
  have hs (n) : IsStoppingTime F (σ n) := by
    intro t
    simp only [σ,Pi.inf_apply,inf_le_iff]
    exact (hτ t).union (h.isStoppingTime_energyStop n t)
  have eq (n) : stopField (σ n) H = stopField (σ n) K := by
    funext s ω y
    simp only [stopField]
    split_ifs with a
    · exact he _ _ _ a.1 (a.2.trans (inf_le_left (a:=τ ω) (b:=energyStop H n ω)))
    rfl
  have hf (n) : MemLp (zeroExtendField (stopField (σ n) H)) 2 (volume.prod (P.prod volume)) := by
    rw [← stopField_stopField (H:=H) (σ:=σ n) (τ:=energyStop H n) inf_le_right]
    exact stopField_memLp (hs n) (h.memLp_energyStop n)
  have kf (n) : MemLp (zeroExtendField (stopField (σ n) K)) 2 (volume.prod (P.prod volume)) := by
    rw [← eq n]
    exact hf n
  have hei (n) : integralUpTo W (h.stopField (hs n)) (hf n) T =
      integralUpTo W (k.stopField (hs n)) (kf n) T := by
    congr 1
    exact eq n
  filter_upwards [(hl.isLocalizingSequence h).tendsto_top,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W h hl (hs n) (hf n) T,
    ae_all_iff.mpr fun n => Gaussian.localIntegral_agrees_stop W k kl (hs n) (kf n) T] with ω hv hh hk ht
  obtain ⟨n,hn⟩ := (hv.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have hu : (T : WithTop ℝ≥0) ≤ σ n ω := le_inf ht hn.le
  rw [hh n hu,hk n hu,hei n]

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem jump_local {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    {H K : Ω → Stable.Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}
    (hi : Stable.IsIntegral D H I) (hj : Stable.IsIntegral D K J) :
    ∀ᵐ ω ∂P, H ω = K ω → ∀ t, I t ω = J t ω := by
  classical
  let V := fun t ω => if H ω = K ω then J t ω else I t ω
  have hv : Stable.IsIntegral D H V := by
    intro T ε he
    have hh := (hi T ε he).add (hj T ε he)
    rw [zero_add] at hh
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ => zero_le) ?_
    intro n
    apply le_trans _ (measure_union_le _ _)
    apply measure_mono
    rintro ω ⟨t,ht,h⟩
    by_cases hx : H ω = K ω
    · exact Or.inr ⟨t,ht,by simpa [V,hx] using h⟩
    exact Or.inl ⟨t,ht,by simpa [V,hx] using h⟩
  filter_upwards [hi.unique hv] with ω h he t
  simpa [V,he] using h t

end G17Closed.Actual
