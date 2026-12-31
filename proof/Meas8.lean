import Drift7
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
theorem sharp_max {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    Continuous (fun t : ℝ => P.sharp b (max 0 t)) :=
  (P.sharp_cont (one hb)).comp_continuous (by fun_prop) (fun x => le_max_left (0:ℝ) x)
theorem sharp_meas {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (z : X → ℝ) (hm : Measurable z) (hp : ∀ x, 0 ≤ z x) :
    Measurable (fun x => P.sharp b (z x)) := by
  simpa only [Function.comp_def,max_eq_right (hp _)] using (P.sharp_max hb).measurable.comp hm

theorem H_meas {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (z : X → ℝ) (hm : Measurable z) (hp : ∀ x, 0 ≤ z x) :
    Measurable (fun x => P.H b (z x)) := by
  let V : X × ℝ → ℝ := fun p => if p.2 ≤ z p.1 then P.sharp b (max 0 p.2) else 0
  have hv : Measurable V :=
    Measurable.ite (measurableSet_le measurable_snd (hm.comp measurable_fst))
      ((P.sharp_max hb).measurable.comp measurable_snd) measurable_const
  have e : (fun x => P.H b (z x)) = fun x => ∫ y in Ioi (0:ℝ), V (x,y) := by
    funext x
    have g : (fun y => V (x,y)) = (Iic (z x)).indicator (fun y => P.sharp b (max 0 y)) := by
      funext y
      simp [V,Set.indicator]
    have eq : Iic (z x) ∩ Ioi (0:ℝ) = Ioc 0 (z x) := by
      ext y
      simp [and_comm]
    rw [H,intervalIntegral.integral_of_le (hp x),g,integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic,eq]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    simp only [max_eq_right hy.1.le]
  rw [e]
  exact (hv.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))).measurable

theorem law_moments (κ : Kernel X ℝ) [IsMarkovKernel κ] :
    Measurable (fun x => G (κ x)) ∧ Measurable (fun x => C (κ x)) := by
  have g0 : Measurable g := by unfold g;fun_prop
  have k0 : Measurable (Function.uncurry Unified.Theory08.K) := by
    unfold Function.uncurry Unified.Theory08.K
    fun_prop
  refine ⟨(g0.stronglyMeasurable.integral_kernel (κ := κ)).measurable,?_⟩
  have e : (fun x => C (κ x)) =
      fun x => ∫ p, Function.uncurry Unified.Theory08.K p ∂(κ ×ₖ κ) x := by
    funext x
    rw [Kernel.prod_apply]
    have hi : Integrable (Function.uncurry Unified.Theory08.K) ((κ x).prod (κ x)) :=
      (integrable_const (1:ℝ)).mono' k0.aestronglyMeasurable
        (Eventually.of_forall (fun p => K_bound p.1 p.2))
    rw [integral_prod _ hi]
    rfl
  rw [e]
  exact (k0.stronglyMeasurable.integral_kernel (κ := κ ×ₖ κ)).measurable

structure Readable (q : X → State) : Prop where
  mass : Measurable (fun x => (q x).z)
  law : ∃ κ : Kernel X ℝ, IsMarkovKernel κ ∧ ∀ x, κ x = (q x).n

theorem tests_meas (A : Suite) (q : X → State) (hq : Readable q) :
    Measurable (fun x => P.psi A (q x).z (q x).n) ∧
    Measurable (fun x => P.test A (q x).z (q x).n) ∧
    Measurable (fun x => P.H A.F (q x).z) := by
  obtain ⟨κ,hκ,he⟩ := hq.law
  obtain ⟨hg,hc⟩ := law_moments κ
  simp_rw [he] at hg hc
  have h := hq.mass
  have hs := P.sharp_meas A.s _ h (fun x => (q x).nz)
  have hj := P.sharp_meas A.j _ h (fun x => (q x).nz)
  have hw := P.sharp_meas A.w _ h (fun x => (q x).nz)
  have hp := (h.mul hs).add ((h.mul hj).mul hc) |>.add ((h.mul hw).mul hg)
  exact ⟨hp,hp.sub (P.H_meas A.hB _ h (fun x => (q x).nz)),
    P.H_meas A.hF _ h (fun x => (q x).nz)⟩
#print axioms tests_meas
end Gen.Par