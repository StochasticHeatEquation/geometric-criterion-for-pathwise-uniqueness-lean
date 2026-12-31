import Meas8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
variable {X : Type*} [MeasurableSpace X]
def safeLaw (m : Measure ℝ) (h x : ℝ) :=
  if 0 < ∫ y, P.weight h x y ∂m then normalized (P.weight h x) (P.coordT h x) m
  else Measure.dirac (0:ℝ)

def stateAt (m : Measure ℝ) (h x : ℝ) (hh : 0 < h) : State where
  z := ∫ y, P.weight h x y ∂m
  nz := integral_nonneg (fun y => (P.wp hh x y).le)
  n := P.safeLaw m h x
  prob := by
    unfold safeLaw
    split
    next he => exact normalized_probability (fun y => (P.wp hh x y).le) (P.tw h x) he
    infer_instance

theorem readable_state (m : Kernel X ℝ) [IsSFiniteKernel m] {h x : X → ℝ}
    (hh : Measurable h) (hx : Measurable x) (hp : ∀ u, 0 < h u) :
    Readable (fun u => P.stateAt (m u) (h u) (x u) (hp u)) := by
  let W : X × ℝ → ℝ := fun p => P.weight (h p.1) (x p.1) p.2
  let T : X × ℝ → ℝ := fun p => P.coordT (h p.1) (x p.1) p.2
  let z := fun u => ∫ y, W (u,y) ∂m u
  have hw : Measurable W := by unfold W weight;fun_prop
  have ht : Measurable T := by unfold T coordT;fun_prop
  have hz : Measurable z := (hw.stronglyMeasurable.integral_kernel_prod_right' (κ := m)).measurable
  have he : Measurable (fun u => P.safeLaw (m u) (h u) (x u)) := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    let g := (T ⁻¹' s).indicator (fun p => ENNReal.ofReal (W p))
    have hg : Measurable g := hw.ennreal_ofReal.indicator (ht hs)
    have eq : (fun u => P.safeLaw (m u) (h u) (x u) s) =
        fun u => if 0 < z u then ENNReal.ofReal (1/z u) * (∫⁻ y, g (u,y) ∂m u)
        else Measure.dirac (0:ℝ) s := by
      funext u
      unfold safeLaw
      change (if 0 < z u then normalized (P.weight (h u) (x u)) (P.coordT (h u) (x u)) (m u) else Measure.dirac (0:ℝ)) s = _
      split
      · rw [normalized,Measure.smul_apply,Measure.map_apply (P.tw _ _) hs,
          withDensity_apply _ ((P.tw _ _) hs),← lintegral_indicator ((P.tw _ _) hs),smul_eq_mul]
        rfl
      · rfl
    rw [eq]
    exact Measurable.ite (measurableSet_lt measurable_const hz)
      ((measurable_const.div hz).ennreal_ofReal.mul (hg.lintegral_kernel_prod_right' (κ := m)))
      measurable_const
  let κ : Kernel X ℝ := ⟨_,he⟩
  exact ⟨hz,κ,⟨fun u => (P.stateAt (m u) (h u) (x u) (hp u)).prob⟩,fun _ => rfl⟩

theorem state_ac (ρ : ℝ → ℝ) (h x : ℝ) (hh : 0 < h) (hz : 0 < P.q1 ρ x h) :
    (P.stateAt (ac ρ) h x hh).n = P.law h x ρ := by
  change P.safeLaw (ac ρ) h x = _
  unfold safeLaw
  exact if_pos hz
#print axioms readable_state
end Gen.Par