import Unified.Laplace30.Line34Project
import Unified.Laplace30.Line34Output
import Unified.Laplace30.Line34Kernel
import Unified.Laplace30.Line34Limit

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}

open Metric

omit m in
theorem integrand_ball {p : ℝ × ℝ} {n : ℕ} (hb : closedBall p (Past.radius n) ⊆ slab T)
    (b : Local16.Strong.Fixed δ.val) (γ : ℝ) (f : ScalarField Ω) (z : (Ω × ℝ≥0) × ℝ) :
    (⨍ q in closedBall p (Past.radius n),
      Theory12.plain (integrand34 T (DC30.coef T b.A b.ξ γ id f) q) z) =
        Theory12.plain (project (ball34 p n) b γ T f) z := by
  have he : (∫ q in closedBall p (Past.radius n), freeImpulse T z.1.2 z.2 q) =
      ∫ q in closedBall p (Past.radius n), Conv.atom T z.1.2 z.2 q := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall,
      ae_restrict_of_ae (Conv.atom_ae T z.1.2 z.2)] with q hq h
    exact (agree_kernel z.1.2 z.2 (hb hq)).trans h.symm
  simp only [Theory12.plain,integrand34,project,whiteWeight,w34,Real.toNNReal_coe,ball34_inner,
    setAverage_eq,integral_mul_const,he,smul_eq_mul,mul_assoc]

/-- A capped Hilbert-space equation gives the free line row on the very same strip.
The test-dependent exceptional sets are used only at countably many radii for fixed p. -/
theorem free_row (ok : RootAux.Admissible δ.val γ) (ht : 0 < T)
    (hC : StripsFor b ok T C) (hm : 0 < M)
    (hf : Capped D freeHeat T b.A M (quot34 b γ f 0) f (sourceHeat Ω ν))
    (i : MemLp (frame T f) 2 (planeNoise P)) :
    FreeRow D C hm ν T (frame T f) (emit b.A b.ξ γ loc (frame T f)) := by
  have dp := coef_pred (T:=(T:ℝ)) (ξ:=b.ξ) (γ:=γ) b.interval.convex measurable_id hf.1
  have di := coef_mem b.interval.convex b.pos (gamma0 ok) ok.sub.le measurable_id hf.1 i
  obtain ⟨Z,hZ,hval⟩ := hf.2.2 T le_rfl
  filter_upwards [output_approx ht ν hf.1 i,integrand_approx ht dp di] with p ho hi
  intro hp
  obtain ⟨X,Y,hx,hy,ey⟩ := ho
  obtain ⟨U,W,hu,hw,ew⟩ := hi
  have ha : ∀ᶠ n in atTop, ∃ g : ScalarField Ω,
      (⇑(W n) =ᵐ[baseMeasure P] Theory12.plain g) ∧ Read D C hm (Y n) g := by
    filter_upwards [inside hp] with n hn
    have he : ⇑(W n) =ᵐ[baseMeasure P] Theory12.plain (project (ball34 p n) b γ T f) :=
      (ew n).trans (Eventually.of_forall (integrand_ball hn b γ f))
    obtain ⟨q,j,hj⟩ := project_read ok hC hm hf hZ (ball34 p n) ((Lp.memLp _).ae_eq he)
    refine ⟨_,he,q,j,?_⟩
    filter_upwards [ey n,hval,hj] with ω hv hv' hh
    exact hv.trans ((output_ball hn hv').trans hh)
  obtain ⟨r,v,hv⟩ := read_limit D C hm hy hw (integrand_pred p T dp) hu ha
  rw [← integrand_bind T b γ f p]
  rw [initialHeat_eq ν hp] at hx
  exact ⟨r,v,hx.symm.trans hv⟩

end Unified.Laplace30.DualOrder.Line34
end
