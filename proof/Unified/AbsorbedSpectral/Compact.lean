import Unified.AbsorbedSpectral.Cut
import Unified.Theory12.HeatAbsorbedProfileVague

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (density positiveL1loc localL1)
open Theory12.HAP (localCompact mass128)
open Local17 Local17.Physical

def representativeSet (K : Set Profile) : Set (ℝ → ℝ) :=
  {g | ∃ p ∈ K, g =ᵐ[volume] read p}

def integrableLevel (K : Set Profile) (M : ℝ) : Set (ℝ → ℝ) :=
  {g ∈ representativeSet K | Integrable g ∧ 0 ≤ᵐ[volume] g ∧ mass128 g ≤ M}

theorem representative_localCompact {K : Set Profile} (hK : IsCompact K) (M : ℝ) :
    localCompact (integrableLevel K M) := by
  apply Theory12.HAP.localCompact_of_localL1 (A:=integrableLevel K M) (D:=representativeSet K) (fun g hg => hg.1)
  · rintro g ⟨p,hp,he⟩
    exact (read_pos p).1.congr he.symm
  · intro u hu
    choose p hp he using hu
    obtain ⟨q,hq,j,hj,lim⟩ := hK.tendsto_subseq hp
    refine ⟨read q,⟨q,hq,EventuallyEq.rfl⟩,j,hj,?_⟩
    have h := profile_local lim
    intro n
    apply (h n).congr
    intro k
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (he (j k))] with y hy
    simp only [Function.comp_apply,hy]

theorem integrableLevel_spec {K : Set Profile} {M : ℝ} (g : ℝ → ℝ)
    (h : g ∈ integrableLevel K M) :
      Integrable g ∧ 0 ≤ᵐ[volume] g ∧ mass128 g ≤ M := h.2

theorem density_eq_ae {g h : ℝ → ℝ} (mg : AEMeasurable g volume)
    (mh : AEMeasurable h volume) (pg : 0 ≤ᵐ[volume] g) (ph : 0 ≤ᵐ[volume] h)
    (he : density g = density h) : g =ᵐ[volume] h := by
  have H := (withDensity_eq_iff_of_sigmaFinite mg.ennreal_ofReal mh.ennreal_ofReal).mp he
  filter_upwards [H,pg,ph] with y hy hg hh
  exact (ENNReal.ofReal_eq_ofReal_iff hg hh).mp hy

theorem mass128_eq {g : ℝ → ℝ} {μ : FM}
    (ig : Integrable g) (pg : 0 ≤ᵐ[volume] g)
    (he : density g = (μ : Measure ℝ)) :
    mass128 g = moment μ 128 := by
  rw [Physical.moment,← he,density,integral_withDensity_eq_integral_toReal_smul₀
    ig.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  unfold mass128
  apply integral_congr_ae
  filter_upwards [pg] with y hy
  rw [ENNReal.toReal_ofReal hy,smul_eq_mul,mul_comm]

theorem cut_in_level {K : Set Profile} {M : ℝ} {p : Profile} {g : ℝ → ℝ} {μ : FM}
    (hp : p ∈ K) (ig : Integrable g) (pg : 0 ≤ᵐ[volume] g)
    (he : density g = (μ : Measure ℝ)) (hp' : density (read p) = (μ : Measure ℝ))
    (hY : moment μ 128 ≤ M) :
    g ∈ integrableLevel K M := by
  refine ⟨⟨p,hp,density_eq_ae ig.aestronglyMeasurable.aemeasurable
    (read_pos p).1.aestronglyMeasurable.aemeasurable pg (read_pos p).2 (he.trans hp'.symm)⟩,
    ig,pg,(mass128_eq ig pg he).trans_le hY⟩

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.representative_localCompact
#print axioms Unified.AbsorbedSpectral.cut_in_level
