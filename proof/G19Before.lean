import G19RestartDrivers

open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Physical27 Unified.LinearInputs16
open scoped NNReal ENNReal Topology InnerProductSpace Unified.Conv
noncomputable section
namespace SHEUnified.Group19.Killed.Full
open DotIntegrals.Future

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T l r s : ℝ≥0} {C Cm : Set Ω} {Θ : Ω → Ω}
    {μm μp : Start Ω} {bm bp um up : Field Ω} {Ym Yp Mm Mp : Process Ω}
    {α : ℝ} {A : Segment} {μ : Start Ω} {b u : Field Ω}
    {Xm Xp X : ℝ≥0 → Start Ω}

variable {V : Family Ω Conv.Space} {S : Family Ω ℝ}

open Unified.Theory10

def NoPast (P : Measure Ω) (V : Family Ω Conv.Space) (α : ℝ) (F : Filtration ℝ≥0 m) :=
  ∀ (K : Flow) (t T : ℝ≥0) (b u : Field Ω) (M : ℝ≥0 → Ω → Conv.Space),
    BoundedMultiplier F t T α b → good P F t T u →
    V t T (asField (Killed.drive (K.vector T) b u)) M →
    ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ t → M T w p = 0

theorem prior_zero {M : ℝ≥0 → Ω → Conv.Space}
    (h : ∀ x : Conv.Space, ∀ᵐ w ∂P, inner ℝ (past t x) (M T w) = 0) :
    ∀ᵐ w ∂P, ∀ᵐ p ∂Clock.spaceTime T, p.1.toNNReal ≤ t → M T w p = 0 := by
  filter_upwards [ae_all_iff.mpr (fun i => h (Conv.basis i))] with w hw
  have he : past t (M T w) = 0 := by
    apply Conv.basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,← past_inner,
      hw i,inner_zero_right]
  have hp := past_ae t (M T w)
  rw [he] at hp
  filter_upwards [hp.filter_mono (ae_mono (time_le T)),
    (Lp.coeFn_zero ℝ 2 (volume : Measure Plane)).filter_mono (ae_mono (time_le T))]
    with p h1 h2 ht
  rw [indicator_of_mem (show p ∈ Prod.fst ⁻¹' Iic (t:ℝ) from
    Real.toNNReal_le_iff_le_coe.mp ht),h2,Pi.zero_apply] at h1
  exact h1.symm

theorem prior_integrand (K : Flow) (t T : ℝ≥0) (b u : Field Ω) (x : Conv.Space)
    (s : ℝ≥0) (w : Ω) (y : ℝ) (h : t < s) :
    inner ℝ (past t x) (asField (Killed.drive (K.vector T) b u) s w y) = 0 := by
  have hs : 0 < s := lt_of_le_of_lt (show 0 ≤ t from bot_le) h
  simpa only [asField,Killed.drive,read,Real.toNNReal_coe,Theory10.drive,if_pos hs,branch]
    using past_drive (branch K) x b u T t s w y h

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem white_prior (W : WhiteNoise P F) : NoPast P (whiteGraph W Conv.basis) 2 F := by
  rintro K t T b u M _ _ ⟨p,l,j⟩
  apply prior_zero
  intro x
  obtain ⟨g,h,e⟩ := j.scalarize (past t x)
  have hz := Tail.local_zero_before W g h (r:=T) (by
    intro s hs w y
    rw [Tail.window]
    split
    · next hp => exact prior_integrand K t T b u x s w y hp.1
    exact inner_zero_right _ )
  filter_upwards [e,hz] with w hw hw'
  rw [hw,hw',Pi.zero_apply,mul_zero]

theorem marked_prior {a : Stable.Index} (D : Stable.MarkedPRM a P F) :
    NoPast P (markedGraph D Conv.basis) a.val F := by
  rintro K t T b u M hb hu ⟨p,j⟩
  apply prior_zero
  intro x
  have hk := whole_bound K T
  have fin := asField_clock (zero_lt_one.trans a.property.1)
    (Killed.drive_pred hk hb.pred_b hu.1) (drive_alpha a.property.2.le hk hb hu)
  have hg := j.scalarize p MeasurableSet.univ fin (past t x)
  have e : Stable.markedSlice (fun w s y => inner ℝ (past t x)
      (asField (Killed.drive (K.vector T) b u) s w y)) t T univ = 0 := by
    funext z
    by_cases hz : z.2.1 ∈ Ioc t T
    · have he := prior_integrand K t T b u x z.2.1 z.1 z.2.2.1 hz.1
      simp [Stable.markedSlice,indicator,he]
    simp [Stable.markedSlice,indicator,hz]
  rw [e] at hg
  filter_upwards [hg.unique (Stable.Compensated.zero D)] with w hw
  exact hw T

end SHEUnified.Group19.Killed.Full
end
