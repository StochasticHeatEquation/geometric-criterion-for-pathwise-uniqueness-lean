import L42RFull

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
open Unified.AbsorbedSpectral (RawPair GlobalRecords)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic RawPair.m RawPair.pr RawPair.rc RawPair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ}

/-- A row of the original weak-solution law, with exactly the
square-root loss in the paper. -/
def commonNoiseD (Φ : FM → ℝ) (k ρ t : ℝ) (w : RawPair.{v} i γ) : ℝ :=
  Real.sqrt (Φ w.μ * Φ w.ν) -
    ∫ a, Real.sqrt (((1-t)^(-ρ) * Φ (focus (1-t) k 0 (w.X t.toNNReal a))) *
      ((1-t)^(-ρ) * Φ (focus (1-t) k 0 (w.U t.toNNReal a)))) ∂w.P

/-- All data in the raw law are retained. Only the proofs of
regularity of the two power solutions are supplied. -/
def boxPair (hl : 0 < L) (w : RawPair.{v} i γ) (hx : inBox L w.μ) (hy : inBox L w.ν) :
    Pair.{v} i γ L :=
  ⟨w.Ω,w.P,w.F,w.μ,w.ν,hx,hy,w.X,w.U,w.u,w.v,
    (weak_pair_in_box hl hx hy).mpr w.common⟩

theorem of_boxPair (hl : 0 < L) (w : RawPair.{v} i γ) (hx : inBox L w.μ) (hy : inBox L w.ν) :
    RawPair.ofPair (boxPair hl w hx hy) = w := rfl

theorem full_profile_eq {x y : Profile} (h : read x =ᵐ[volume] read y) : x = y := by
  apply Subtype.ext
  funext m
  apply Lp.ext
  have he : read x =ᵐ[bandMeasure m] read y := ae_restrict_of_ae h
  exact (read_cut x m).trans (he.trans (read_cut y m).symm)

/-- In each row the two processes have the same physical driver.
The limits retain both heat readings. Every prescribed subsequential
law of the full records is supported on equality of the two profiles. -/
theorem common_noise_full_limit (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) ρ Φ)
    (loc : levelExtensions Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    (w : ℕ → RawPair.{v} i γ)
    (hbox : ∀ n, inBox L (w n).μ ∧ inBox L (w n).ν)
    (hd : Tendsto (fun n => commonNoiseD Φ (powerIndex (orderedAlpha i) γ) ρ t (w n))
      atTop (𝓝 0)) :
    ∀ s ∈ Ioo (0:ℝ) t, ∃ Q : ℕ → ProbabilityMeasure Slice,
      (∀ n, GlobalRecords (powerIndex (orderedAlpha i) γ) s (w n) (Q n)) ∧
      (∀ j : ℕ → ℕ, Tendsto j atTop atTop →
        ∃ (u : ℕ → ℕ) (R : ProbabilityMeasure Slice),
          StrictMono u ∧ Tendsto (fun n => Q (j (u n))) atTop (𝓝 R)) ∧
      ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ R : ProbabilityMeasure Slice,
        Tendsto (fun n => Q (j n)) atTop (𝓝 R) →
        ∀ᵐ z ∂(R : Measure Slice), atLevel (read z.1.1) z.2.1 ∧ atLevel (read z.1.2) z.2.2 ∧
          z.1.1 = z.1.2 := by
  intro s hs
  let p := fun n => boxPair hl (w n) (hbox n).1 (hbox n).2
  obtain ⟨Q,r,tight,supp⟩ := rigid_full_slices hg e loc hl ht p hd s hs
  refine ⟨Q,r,tight,fun j hj R lim => ?_⟩
  filter_upwards [supp j hj R lim] with z hz
  exact ⟨hz.1,hz.2.1,full_profile_eq hz.2.2⟩

/-- The original joint laws with the paper's spectral assumptions for
one and the same function. The row spaces, starts and drivers may vary. -/
theorem rigid_common_noise_original (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hr : ρ ∈ Ioo (0:ℝ) (1/2)) (hm : Measurable Φ) (h0 : Φ 0 = 0)
    (hn : ∀ μ, 0 ≤ Φ μ)
    (unit : (⨆ μ : Local17.Physical.State, Φ μ.val / wide μ.val) = 1)
    (lo : ∀ y : ℝ, 0 < y → (∃ μ, inBox y μ) →
      0 < sInf (Φ '' {μ | inBox y μ}))
    (eig : ∀ b ∈ Ioc (0:ℝ) 1, ∀ μ, readQ (orderedKernel.{v} i hg) focus
      (powerIndex (orderedAlpha i) γ) b Φ μ = b ^ ρ * Φ μ)
    (loc : ∀ B : ℝ, 0 < B → ∃ g : Measure ℝ → ℝ,
      (∀ μ : FM, moment μ 128 ≤ B → g μ = Φ μ) ∧
      ∀ (q : ℕ → Measure ℝ) (μ : Measure ℝ),
        (∀ n, IsLocallyFiniteMeasure (q n)) → IsLocallyFiniteMeasure μ →
        (∀ n, withinY (q n) B) → withinY μ B → realVague q μ →
        Tendsto (fun n => g (q n)) atTop (𝓝 (g μ)))
    (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∀ w : RawPair.{v} i γ, inBox L w.μ → inBox L w.ν →
      0 ≤ commonNoiseD Φ (powerIndex (orderedAlpha i) γ) ρ t w) ∧
    ∀ w : ℕ → RawPair.{v} i γ, (∀ n, inBox L (w n).μ ∧ inBox L (w n).ν) →
      Tendsto (fun n => commonNoiseD Φ (powerIndex (orderedAlpha i) γ) ρ t (w n))
        atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ a, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|((w n).u r.toNNReal a y : ℝ) - ((w n).v r.toNNReal a y : ℝ)| ^ γ)
          ∂volume ∂volume ∂(w n).P) atTop (𝓝 0) := by
  have e := spectral_of_normalization hr hm h0 hn (unit_ratio_lub unit)
    (box_lower_of_inf hn lo) eig
  refine ⟨fun w hx hy => D_nonneg hg e hl ht (boxPair hl w hx hy),?_⟩
  intro w hbox hd I hI
  exact rigid_full_to_slab hg e loc hl ht
    (fun n => boxPair hl (w n) (hbox n).1 (hbox n).2) hd I hI

end Unified.JointTransport.Rigidity
end
