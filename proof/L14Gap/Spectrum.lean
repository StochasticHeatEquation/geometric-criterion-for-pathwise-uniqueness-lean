import L14Gap.Discrete
import Group12Main.SumSpectral

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12
namespace SHEUnified.L14Gap
universe v
open Unified Unified.Theory14.StrictVisits
variable {K : Law} {k b α γ : ℝ}

theorem discrete_from_smooth (actual : actualLaw.{0} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (s : Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8)))
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    r ∈ Ico (b^(1/2:ℝ)) 1 ∧ ρ ∈ Ioc (0:ℝ) (1/2) ∧ b^ρ = r ∧
      ∃ F, discreteLimit K k b r (1/8) F ∧ positiveBoxes (restoreZero 0 F) := by
  obtain ⟨Ω,m,P,pr,G,rt,co,X,u,sol⟩ := Strict.atom_law actual
  have hX := (sol.data (Cover11.translated_ne 0) zero_lt_one).1
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨D,dp,upper⟩ := ZoomHits.actual_upper actual
  obtain ⟨_,_,tail⟩ := actual_tail26 actual
  have he (n : ℕ) (j : Fin (Cover11.number b n)) :=
    Cover11.event_common dp measureReal_nonneg
      (inner_cell actual hX bi dp.le (fun μ => (upper μ).1) n j)
  have weight (n : ℕ) (j : Fin (Cover11.number b n)) :
      wide (Cover11.start b n j) ≤ heatKernel 128 0 ^ (1/4:ℝ) := by
    rw [← restore_V]
    exact Cover11.weights b n j
  have access := ZoomAccess.actual_each actual b ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨_,hr,hρ,eq,⟨f,lim,pos,_⟩,_⟩ :=
    actual_of_smoothing actual (tail b bi) (actual_scaling actual) hb s sm access
      (dp.trans_le (le_max_right 4 D)) Cover11.weight_top_pos
      (Strict.central_hit actual hX) (Cover11.cover hb.1 (terminalBoundary X))
      (Cover11.num_common bi D) he weight
  exact ⟨hr,hρ,eq,f,lim,pos⟩

theorem common_from_smooth (actual : actualLaw.{0} K α γ)
    (hb : b ∈ Ioc (0:ℝ) (1/1024))
    (s : Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8)))
    (sm : testSmoothing (transition K (powerIndex α γ) b) (1/8)) :
    let k := powerIndex α γ
    let r := radius (transition K k b)
    let ρ := Real.log r / Real.log b
    ∃ f, discreteLimit K k b (b^ρ) (1/8) f ∧
      let A := average (-Real.log b) (zoomOrbit (full K k) (restoreZero 0 f) ρ)
      let N := weightedNorm V (fun μ : State => A μ.val)
      0 < N ∧ Common K k b ρ (fun μ => A μ / N) := by
  let k := powerIndex α γ
  let r := radius (transition K k b)
  let ρ := Real.log r / Real.log b
  have bi : b ∈ Ioo (0:ℝ) 1 := ⟨hb.1,by linarith [hb.2]⟩
  have small : b ∈ Ioo (0:ℝ) (1/16) := ⟨hb.1,by linarith [hb.2]⟩
  obtain ⟨hr,hρ,eq,f,lim,pos⟩ := discrete_from_smooth actual hb s sm
  obtain ⟨M,hm,off⟩ := unconditional_off actual hb
  have gap := (exponent_of_radius bi hr.1 hr.2.le).2.2
  obtain ⟨A,ha,geom⟩ := Ratio.geometric actual bi gap lim pos hm off
  have rr : r ∈ Icc (Real.sqrt b) 1 := by rw [Real.sqrt_eq_rpow]; exact ⟨hr.1,hr.2.le⟩
  have strict := Strict.strict_actual actual bi rr hm (zero_le_one.trans ha) off geom
  have hp : ρ ∈ Ioo (0:ℝ) (1/2) := ⟨hρ.1,Strict.strict_exponent bi strict⟩
  have disc : discreteLimit K k b (b^ρ) (1/8) f := by rw [eq]; exact lim
  have powers : ∀ n : ℕ, ∀ μ, act (full K k (b^n)) wide μ ≤ A * (b^ρ)^n * wide μ := by
    rw [eq]
    exact geom
  obtain ⟨np,mh,zh,dom,norm,boxes,eig,osc,sq⟩ :=
    actual_period_holder actual small hp.1.le disc pos
  obtain ⟨_,upper,lower⟩ := ZoomHits.zoom_boundary_hits actual
  refine ⟨f,disc,np,hp,mh,zh,dom,norm,boxes,eig,osc,sq,
    Ratio.all_scales actual bi hp.1.le ha powers,
    Ratio.probe_return actual bi hp.1.le disc pos ha powers Ratio.atom,
    ⟨M,hm,fun μ hμ => ?_⟩,upper,fun L hl ne => (lower 1 le_rfl L hl ne).1,
    ZoomAccess.actual_each actual⟩
  rw [← full_read Ratio.wide_m]
  exact off μ hμ


theorem spectral_at_one_ratio (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : 1/α < γ → ∀ K, actualLaw.{0} K α γ →
      Smoothing (transition K (powerIndex α γ) (1/1024)) V (modulus Y cost (1/8))) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G := by
  rcases hg.1.eq_or_lt with he|hs
  · subst γ
    obtain ⟨K,ρ,H,G,w,_⟩ := equality_witness.{v} ha
    exact ⟨K,ρ,H,G,w⟩
  obtain ⟨K,actual,uniq,_⟩ := ZoomHits.zoom_boundary_hits_power.{v} ha hg
  have sb := Slice.actual_image actual (b:=1/1024) (by constructor <;> norm_num)
  have tests := Slice.tests_of_image actual (b := 1/1024) (by constructor <;> norm_num) sb
  obtain ⟨f,disc,pos,common⟩ :=
    common_from_smooth actual ⟨by norm_num,le_rfl⟩ (strict hs K actual) tests
  obtain ⟨G,agrees,levels⟩ := Extension.global_extension common (by constructor <;> norm_num) sb
  exact ⟨K,_,_,G,actual,uniq,ZoomBridge.original_family hg uniq,common,literal_norm common,
    by norm_num,agrees,levels,auxiliary_prices actual common (actual_one_step_family actual)⟩

theorem spectral_and_smoothing_interior (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : 1/α < γ → ∀ K, actualLaw.{0} K α γ →
      ∀ b ∈ Ioo (0:ℝ) 1, interior K (powerIndex α γ) b) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  rcases hg.1.eq_or_lt with he|hs
  · subst γ
    exact equality_witness ha
  have sm := fun K (a : actualLaw.{0} K α γ) b (hb : b ∈ Ioo (0:ℝ) 1) =>
    smooth_interior a hb (strict hs K a b hb)
  obtain ⟨K,ρ,H,G,w⟩ := spectral_at_one_ratio.{v} ha hg
    (fun _ K a => sm K a _ (by constructor <;> norm_num))
  exact ⟨K,ρ,H,G,w,fun b hb => paper_of_smooth w.1 hb (sm K w.1 b hb)⟩

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.spectral_at_one_ratio
#print axioms SHEUnified.L14Gap.spectral_and_smoothing_interior
