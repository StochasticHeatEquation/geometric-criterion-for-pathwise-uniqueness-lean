import CellRiemann

/-! Transport of the actual R4 Brownian integral under a nonsingular map.
There is no shifted-SDE hypothesis. Each coordinate identity may have a
different exceptional set at every time. -/
noncomputable section
open Set Filter MeasureTheory Topology SHEUnified.R4 Unified.Theory12
open scoped NNReal ENNReal
namespace DotCM.Cells.Cross
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {τ : Ω → Ω}
    {H W M : ℝ≥0 → Ω → ℝ} {c : ℝ → ℝ}

theorem ito_meas (hh : ∀ t, Measurable (H t)) (hw : ∀ t, Measurable (W t))
    (n : ℕ) (t : ℝ≥0) : Measurable (itoApprox H W n t) := by
  unfold itoApprox leftSum meshChange meshValues
  exact (Finset.measurable_fun_sum _ fun j _ =>
    (hh _).mul ((hw _).sub (hw _))).add ((hh _).mul ((hw _).sub (hw _)))

section Transport
variable {Δ : Type*} [m' : MeasurableSpace Δ] {Q : Measure Δ} [IsProbabilityMeasure Q]
  {G : Filtration ℝ≥0 m'} {r : Ω → Δ} {H' W' M' : ℝ≥0 → Δ → ℝ}

theorem ito_split
    (he : ∀ s, ∀ᵐ ω ∂P, W' s (r ω) = W s ω + primitive c s) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ n, itoApprox H' W' n t (r ω) =
      itoApprox (fun s ω => H' s (r ω)) W n t ω +
      itoApprox (fun s ω => H' s (r ω)) (fun u _ => primitive c u) n t ω := by
  filter_upwards [he t,ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun j => he (meshTime n j)))]
    with ω ht hm n
  simp only [itoApprox,leftSum,meshValues,meshChange,Pi.sub_apply,ht,hm,add_sub_add_comm,
    mul_add,Finset.sum_add_distrib]
  ring

theorem ito_pull (ht : Measurable r) (hq : QuasiMeasurePreserving r P Q)
    (hh : ∀ s, Measurable (H' s)) (hw : ∀ s, Measurable (W s))
    (hcont : ∀ᵐ ω ∂Q, Continuous (fun s => H' s ω))
    (hc : Measurable c) {K : ℝ} (hk : ∀ s, ‖c s‖ ≤ K)
    (he : ∀ s, ∀ᵐ ω ∂P, W' s (r ω) = W s ω + primitive c s)
    (hi : IsBrownianIntegral Q W' H' M') :
    IsBrownianIntegral P W (fun s ω => H' s (r ω))
      (fun t ω => M' t (r ω) - ∫ s in (0:ℝ)..t, H' s.toNNReal (r ω) * c s) := by
  intro t
  let J := fun s ω => H' s (r ω)
  have hm : ∀ s, Measurable (J s) := fun s => (hh s).comp ht
  rw [exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (ito_meas hm hw n t).aestronglyMeasurable)]
  intro g hg
  obtain ⟨f,hf,hl⟩ := ((hi t).comp hg.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨f,hf,?_⟩
  filter_upwards [hq.ae hl,hq.ae hcont,ito_split (H':=H') he t] with ω h hω h'
  have hd := ito_deterministic (H:=J) (ω:=ω) hω hc hk t
  refine (h.sub (hd.comp (hg.tendsto_atTop.comp hf.tendsto_atTop))).congr' ?_
  apply Eventually.of_forall
  intro n
  exact sub_eq_of_eq_add (h' (g (f n)))

variable {S : Finset ℤ} {Z : S → ℝ≥0 → Ω → ℝ} {Z' : S → ℝ≥0 → Δ → ℝ} {U : ℝ≥0 → Δ → S → ℝ}
    {l : ℝ} {e : S → ℝ} {b : ℝ → ℝ}

def pushed (l : ℝ) (c : S → ℝ≥0 → ℝ) (i : S) (t : ℝ≥0) := Real.sqrt (2/l) * c i t

theorem grid_pull (ht : Measurable r) (hq : QuasiMeasurePreserving r P Q)
    (ha : ∀ t, @Measurable Ω Δ (F t) (G t) r)
    (hw : ∀ i, CellBrownian P F (Z i)) (hb : Continuous b)
    (hu : GaussianGridSolution Q G Z' l e b 0 U)
    {d : S → ℝ≥0 → ℝ} (hd : ∀ i, Measurable (d i)) (bd : ∀ i, ∃ K, ∀ s, ‖d i s‖ ≤ K)
    (he : ∀ i t, ∀ᵐ ω ∂P, Z' i t (r ω) = Z i t ω + primitive (fun s => d i s.toNNReal) t) :
    GaussianGridSolution P F Z l e b (pushed l d) (fun s ω => U s (r ω)) := by
  refine ⟨fun i s => (hu.adapted i s).comp (ha s),hq.ae hu.cont,?_⟩
  intro i
  obtain ⟨K,hK⟩ := bd i
  have hm (s : ℝ≥0) : Measurable (cellNoise l e b U i s) :=
    measurable_const.mul (hb.measurable.comp ((hu.adapted i s).mono (G.le s) le_rfl))
  have hc : ∀ᵐ ω ∂Q, Continuous (fun s => cellNoise l e b U i s ω) :=
    hu.cont.mono fun ω h => continuous_const.mul (hb.comp (h i))
  have hi := ito_pull ht hq hm (fun s => ((hw i).adapted s).mono (F.le s) le_rfl) hc
    ((hd i).comp measurable_id.real_toNNReal) (fun s => hK s.toNNReal) (he i) (hu.equation i)
  have ee (t : ℝ≥0) (ω : Ω) : cellResidual l e b (pushed l d) (fun s ω => U s (r ω)) t ω i =
      cellResidual l e b 0 U t (r ω) i -
        ∫ s in (0:ℝ)..t, cellNoise l e b U i s.toNNReal (r ω) * d i s.toNNReal := by
    have ez : pushPath (0 : S → ℝ≥0 → ℝ) e b (fun s => U s (r ω)) t i = 0 := by
      simp [pushPath,pushTerm]
    rw [cellResidual,cellResidual,ez,sub_zero]
    congr 1
    unfold pushPath
    apply intervalIntegral.integral_congr
    intro s _
    simp only [pushTerm,pushed,cellNoise]
    ring
  intro t
  simp only [ee]
  exact hi t

end Transport
end DotCM.Cells.Cross

#check @DotCM.Cells.Cross.grid_pull
#print axioms DotCM.Cells.Cross.ito_pull
#print axioms DotCM.Cells.Cross.grid_pull
