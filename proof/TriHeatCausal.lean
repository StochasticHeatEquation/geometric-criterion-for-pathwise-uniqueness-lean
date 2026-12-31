import TriHeatMixed

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]

/-- Joint history of the added density and a physical auxiliary record. -/
def recordPast (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (R : Twice P → Δ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Space × Δ)) where
  seq t := (seen (id : Space → Space) t).comap Prod.fst ⊔
    (n ⊓ (productF P F t).map R).comap Prod.snd
  mono' _ _ ht := sup_le_sup
    (MeasurableSpace.comap_mono ((pastFilter (measurable_id (α:=Space))).mono ht))
    (MeasurableSpace.comap_mono (inf_le_inf le_rfl (MeasurableSpace.map_mono
      ((productF P F).mono ht))))
  le' t := sup_le
    ((MeasurableSpace.comap_mono ((pastFilter (measurable_id (α:=Space))).le t)).trans
      measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono inf_le_left).trans measurable_snd.comap_le)

def recordRead (R : Twice P → Δ) (z : Twice P × Space) : Space × Δ := (z.2,R z.1)

def IsCausal (F : Filtration ℝ≥0 m) (G : Filtration ℝ≥0 n) (κ : Kernel Ω Δ) : Prop :=
  ∀ t (D : Set Δ), MeasurableSet[G t] D → Measurable[F t] (fun x => κ x D)

theorem Joint.causal (j : Joint (twice P) f₀ V₀ A B Q₀ φ)
    (hx : ∀ i t, seen (path (V₀ (φ i))) t ≤ productF P F t)
    (hm : ∀ i, Measurable (path (V₀ (φ i))))
    {R : Twice P → Δ} (mr : Measurable R) :
    ∃ (κ : Kernel Ω (Space × Δ)) (_ : IsMarkovKernel κ),
      P ⊗ₘ κ = Q₀.map (fun z => (unfst P z,recordRead R z)) ∧
      IsCausal F (recordPast P F R) κ := by
  have mz : Measurable (recordRead R) := measurable_snd.prodMk (mr.comp measurable_fst)
  let : Nonempty (Space × Δ) := (nonempty_of_isProbabilityMeasure Q₀).map (recordRead R)
  let κ := condDistrib (recordRead R) (unfst P) Q₀
  have h := marginal j
  have he := compProd_map_condDistrib (μ:=Q₀) h.measurable.aemeasurable mz.aemeasurable
  rw [h.map_eq] at he
  refine ⟨κ,inferInstance,he,?_⟩
  intro t
  let L := recordPast P F R
  refine sup_induction (G:=(seen (id : Space → Space) t).comap (Prod.fst : Space × Δ → Space))
    (H:=(n ⊓ (productF P F t).map R).comap (Prod.snd : Space × Δ → Δ))
    (C:=fun D => Measurable[F t] (fun x => κ x D)) ?_ ?_ ?_ ?_
  · simp only [measure_empty]
    exact measurable_const
  · rintro _ _ ⟨D,hd,rfl⟩ ⟨E,he,rfl⟩
    have hd' : MeasurableSet D := (pastFilter (measurable_id (α:=Space))).le t D hd
    have me : MeasurableSet E := he.1
    have me' : MeasurableSet[productF P F t] (R ⁻¹' E) := he.2
    have hset : MeasurableSet ((Prod.fst ⁻¹' D) ∩ (Prod.snd ⁻¹' E)) :=
      (measurable_fst hd').inter (measurable_snd me)
    have hi : (ind ((Prod.fst ⁻¹' D) ∩ (Prod.snd ⁻¹' E))) ∘ recordRead R =
        (Prod.fst ⁻¹' (R ⁻¹' E)).indicator (ind D ∘ Prod.snd) := by
      funext z
      by_cases h' : R z.1 ∈ E <;> by_cases h'' : z.2 ∈ D <;> simp [ind,recordRead,h',h'']
    have ht (s : ℝ≥0) (hs : t < s) : Measurable[F s]
        (fun x => κ x ((Prod.fst ⁻¹' D) ∩ (Prod.snd ⁻¹' E))) := by
      refine kernel_past h mz hset (fun C hc => ?_)
      have e := mixed_past j hx hm hs hc hd me'
      rw [← hi] at e
      exact e
    rw [← Filtration.IsRightContinuous.eq (𝓕:=F),Filtration.rightCont_eq]
    exact Measurable.of_comap_le (le_iInf fun s => le_iInf fun hs => (ht s hs).comap_le)
  · intro D hd md
    have eh : (fun x => κ x Dᶜ) = (fun x => (1:ℝ≥0∞) - κ x D) := by
      funext x
      rw [measure_compl (L.le t D hd) (measure_ne_top _ _),measure_univ]
    rw [eh]
    exact measurable_const.sub md
  · intro D disj md mh
    have eh : (fun x => κ x (⋃ i, D i)) = fun x => ∑' i, κ x (D i) :=
      funext fun x => measure_iUnion disj (fun i => L.le t _ (md i))
    rw [eh]
    let : MeasurableSpace Ω := F t
    exact Measurable.tsum mh

end SHEUnified.TriHeat
end
