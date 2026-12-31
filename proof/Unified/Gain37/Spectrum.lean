import L14Increment.ActualGap
import L14SpectralUniqueness
import Unified.DotTakeover.OrdinaryWindowActualRadiusLimit
import Unified.Local17.ShortMoment
import Unified.ManyLog.Physical

/-! The return estimate is compared on the Dirac probe itself. The
spectral exponent is identified before any sampling constants are chosen. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology NNReal ENNReal
namespace Unified.Gain37
open Local16 Local17 Local17.Physical ManyLog
open SHEUnified SHEUnified.Group12
open DotTakeover.OrdinaryWindowSpectral (actual_radius_limit)
open DotTakeover.OrdinaryWindowActual (canonicalPowerKernel)
universe v
variable {α γ ρ σ k : ℝ} {K : Law} {F : FM → ℝ} {G : Measure ℝ → ℝ}

theorem read_atom (K : Law) {s : ℝ} (hs : 0 < s) (k : ℝ) :
    readQ K focus k s Ratio.testJ Ratio.atom.val =
      ∫ μ : FM, (let z := s^(-k) * Physical.moment μ s
                 z * Real.exp (-z)) ∂K (1-s).toNNReal Ratio.atom.val := by
  unfold readQ
  apply integral_congr_ae
  filter_upwards with μ
  rw [Ratio.testJ, focus_narrow hs]
  rfl

theorem paper_return (w : PaperWitness.{v} α γ K ρ F G) : ManyLog.Return.{0} α γ ρ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨l,u,hl,hu,probe⟩,_⟩ := w.2.2.2.1
  refine ⟨K,w.1,l,max l u,1/2,hl,le_max_left _ _,by norm_num,by norm_num,?_⟩
  intro s hs
  have a := probe s ⟨hs.1,by linarith [hs.2]⟩
  rw [read_atom K hs.1] at a
  exact ⟨a.1,a.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg hs.1.le _))⟩

theorem powers {l u h : ℝ} (hl : 0 < l) (hh : 0 < h)
    (both : ∀ s ∈ Ioc (0:ℝ) h, l*s^ρ ≤ u*s^σ) : σ ≤ ρ := by
  by_contra! lt
  let f := fun x : ℝ => u * x ^ (σ-ρ)
  have hf : ContinuousAt f 0 :=
    continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (sub_pos.mpr lt).le))
  have hz : f 0 < l := by
    simpa only [f, Real.zero_rpow (sub_pos.mpr lt).ne', mul_zero] using hl
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < l :=
    (hf.eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds
  obtain ⟨x,hx,h1,hlt⟩ := (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < h ∧ f x < l by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh),
      small] with x h z hz using ⟨h,z,hz⟩).exists
  have t := mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hx ρ)
  dsimp only [f] at t
  rw [mul_assoc,← Real.rpow_add hx,sub_add_cancel] at t
  exact (not_lt_of_ge (both x ⟨hx,h1.le⟩)) t

theorem same_return (w : PaperWitness.{v} α γ K ρ F G)
    (r : ManyLog.Return.{v} α γ σ) : σ = ρ := by
  obtain ⟨J,hJ,c,C,h₀,hc,_,hh,hh',bnd⟩ := r
  have he := w.2.1 J hJ
  subst J
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨l,u,hl,_,probe⟩,_⟩ := w.2.2.2.1
  apply le_antisymm
  · apply powers (u:=C) hl hh
    intro s hs
    have a := probe s ⟨hs.1,hs.2.trans hh'.le⟩
    rw [read_atom K hs.1] at a
    exact a.1.trans (bnd s hs).2
  · apply powers (u:=u) hc hh
    intro s hs
    have a := probe s ⟨hs.1,hs.2.trans hh'.le⟩
    rw [read_atom K hs.1] at a
    exact (bnd s hs).1.trans a.2

/-- The precise identity, for the original K and the original exponent.
The second Common witness only certifies the radius formula. -/
theorem paper_radius (ok : RootAux.Admissible α γ) (w : PaperWitness.{v} α γ K ρ F G) :
    radius (transition K (powerIndex α γ) (1/1024)) = (1/1024:ℝ)^ρ := by
  have hg : 1/α ≤ γ ∧ γ < 1 := ⟨ok.power,ok.sub⟩
  have hb : (1/1024:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have h : (1/1024:ℝ) ∈ Ioc (0:ℝ) (1/1024) := ⟨hb.1,le_rfl⟩
  have surv := Increment.local_actual w.1 (Increment.windows_of_gap hg (L14Increment.all_gap hg)) hb
  have sm := Slice.actual_tests w.1 hb
  obtain ⟨_,_,he,_⟩ := discrete_from_local w.1 h surv sm
  obtain ⟨_,_,_,c⟩ := common_spectral w.1 h surv sm
  have eq := le_antisymm (w.2.2.2.1.probe_exponent_le c)
    (c.probe_exponent_le w.2.2.2.1)
  exact he.symm.trans (congrArg (fun x : ℝ => (1/1024:ℝ)^x) eq)

theorem canonical_eq (ok : RootAux.Admissible α γ) (actual : actualLaw.{0} K α γ) :
    canonicalPowerKernel ok = K := by
  rcases actual with ⟨hg,e,rfl,_⟩ | ⟨δ,hg,e,rfl,_⟩
  · subst α
    simp [canonicalPowerKernel]
  · subst α
    unfold canonicalPowerKernel
    rw [dite_eq_right δ.property.2.ne]

def Radius (ok : RootAux.Admissible α γ) (ρ : ℝ) : Prop :=
  ∃ b ∈ Ioo (0:ℝ) 1,
    radiusLimit (transition (canonicalPowerKernel ok) (powerIndex α γ) b) (b^ρ)

theorem exact_limit (ok : RootAux.Admissible α γ) (w : PaperWitness.{v} α γ K ρ F G) :
    radiusLimit (transition (canonicalPowerKernel ok) (powerIndex α γ) (1/1024))
      ((1/1024:ℝ)^ρ) := by
  rw [canonical_eq ok w.1, ← paper_radius ok w]
  exact actual_radius_limit w.1 (by constructor <;> norm_num)

theorem radius_of_paper (ok : RootAux.Admissible α γ) (w : PaperWitness.{v} α γ K ρ F G) :
    Radius ok ρ :=
  ⟨1/1024,by constructor <;> norm_num,exact_limit ok w⟩

theorem strict (ok : RootAux.Admissible α γ) :
    ∃ (K : Law) (ρ : ℝ) (F : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ F G ∧
      ρ ∈ Ioo (0:ℝ) (1/2) ∧ canonicalPowerKernel ok = K ∧
      ManyLog.Return.{0} α γ ρ ∧ Radius ok ρ := by
  obtain ⟨K,r,F,G,w,_⟩ := L14Increment.strict_spectrum.{v}
    ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩
  exact ⟨K,r,F,G,w,w.2.2.2.1.1,canonical_eq ok w.1,paper_return w,radius_of_paper ok w⟩

theorem radius_of_return (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ) :
    Radius ok ρ := by
  obtain ⟨_,_,_,_,w,_,_,_,rad⟩ := strict.{v} ok
  rw [same_return w r]
  exact rad

end Unified.Gain37
