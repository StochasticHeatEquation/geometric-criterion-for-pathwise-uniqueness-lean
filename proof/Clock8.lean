import Drift7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)


-- One common threshold clock for the whole window. The cap T encodes empty infimum.
def commonClock (T : ℝ) (Z mass Aj A₂ : ℝ → ℝ) (m : ℕ) :=
  sInf (insert T {s ∈ Icc 0 T | Z s < 1 / ((m : ℝ)+1) ∨
    (m:ℝ)+1 < max (mass s) (max (Aj s) (A₂ s))})

theorem clock_bounds {T : ℝ} (hT : 0 ≤ T) (Z mass Aj A₂ : ℝ → ℝ) (m : ℕ) :
    commonClock T Z mass Aj A₂ m ∈ Icc 0 T := by
  unfold commonClock
  have low : ∀ x ∈ insert T {s ∈ Icc 0 T | Z s < 1 / ((m : ℝ)+1) ∨
    (m:ℝ)+1 < max (mass s) (max (Aj s) (A₂ s))}, 0 ≤ x := by
    intro x hx
    rcases hx with rfl|hx
    · exact hT
    exact hx.1.1
  exact ⟨le_csInf ⟨T,mem_insert _ _⟩ low,csInf_le ⟨0,low⟩ (mem_insert _ _)⟩

theorem clock_mono {T : ℝ} (hT : 0 ≤ T) (Z mass Aj A₂ : ℝ → ℝ) :
    Monotone (commonClock T Z mass Aj A₂) := by
  intro m n hmn
  have le : (m:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hmn 1
  unfold commonClock
  apply le_csInf ⟨T,mem_insert _ _⟩
  intro y hy
  apply csInf_le
  · refine ⟨0,?_⟩
    intro x hx
    rcases hx with rfl|hx
    · exact hT
    exact hx.1.1
  rcases hy with rfl|⟨hy,he⟩
  · exact mem_insert _ _
  refine Or.inr ⟨hy,?_⟩
  rcases he with hz|hm
  · exact Or.inl (hz.trans_le (one_div_le_one_div_of_le (by positivity) le))
  exact Or.inr (le.trans_lt hm)

-- The left limit at absorption and the absence of negative jumps suffice.
-- In particular a stationary sequence at the absorption time is allowed.
theorem stop_alt (q : ℝ → State) (τ : ℕ → ℝ) {s L T : ℝ} (hs : s < T)
    (lim : Tendsto τ atTop (𝓝 L)) (before : ∀ m, τ m ≤ L)
    (endcase : L = T ∨ ∀ t ∈ Icc L T, (q t).z = 0)
    (left : ∃ l : ℝ, 0 ≤ l ∧ l ≤ (q L).z ∧
      Tendsto (fun t => (q t).z) (𝓝[<] L) (𝓝 l)) :
    (∀ᶠ i in atTop, s < τ i ∧ q (min s (τ i)) = q s) ∨
    ((q s).z = 0 ∧ Tendsto (fun i => (q (min s (τ i))).z) atTop (𝓝 0)) := by
  rcases lt_or_ge s L with h|h
  · left
    filter_upwards [lim.eventually (Ioi_mem_nhds h)] with i hi
    exact ⟨hi,by rw [min_eq_left (mem_Ioi.mp hi).le]⟩
  right
  have he := endcase.resolve_left (by linarith)
  refine ⟨he s ⟨h,hs.le⟩,?_⟩
  obtain ⟨l,hl,hq,ht⟩ := left
  have zL := he L ⟨le_rfl,h.trans hs.le⟩
  have el : l = 0 := by linarith
  rw [el] at ht
  have hc : ContinuousWithinAt (fun t => (q t).z) (Iic L) L := by
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt]
    simpa only [zL] using ht
  have hτ : Tendsto τ atTop (𝓝[≤] L) :=
    tendsto_inf.mpr ⟨lim,tendsto_principal.mpr (Eventually.of_forall before)⟩
  have ht' := hc.tendsto.comp hτ
  rw [zL] at ht'
  exact ht'.congr' (Eventually.of_forall (fun i => by
    simp only [Function.comp_apply,min_eq_right ((before i).trans h)]))

#print axioms clock_mono
#print axioms stop_alt
end Gen.Par