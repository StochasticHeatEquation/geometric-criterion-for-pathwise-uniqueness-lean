import Unified.DotTakeover.NG.Atom
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {d m : ℕ}

def heatLine (ρ : FiniteMeasure ℝ) (f : Fin d → ℝ → ℝ) (s : ℝ) :=
  origin ρ f + s • heatVector f ρ

def Cylinder (V D : FiniteMeasure ℝ → ℝ) : Prop :=
  ∃ (d : ℕ) (f : Fin d → ℝ → ℝ) (φ : Vec d → ℝ), (∀ i, Test (f i)) ∧
    ContDiff ℝ 2 φ ∧ (∀ ρ, φ (origin ρ f) = V ρ) ∧
    ∀ ρ, HasDerivAt (fun b => φ (heatLine ρ f b)) (D ρ) 0

theorem append_test {f : Fin d → ℝ → ℝ} {g : Fin m → ℝ → ℝ}
    (hf : ∀ i, Test (f i)) (hg : ∀ i, Test (g i)) :
    ∀ i, Test (Fin.append f g i) :=
  Fin.addCases (fun i => by rw [Fin.append_left]; exact hf i)
    (fun i => by rw [Fin.append_right]; exact hg i)

theorem Cylinder.add {V D W E : FiniteMeasure ℝ → ℝ}
    (hv : Cylinder V D) (hw : Cylinder W E) :
    Cylinder (fun ρ => V ρ + W ρ) (fun ρ => D ρ + E ρ) := by
  obtain ⟨d,f,φ,hf,hφ,hv,hd⟩ := hv
  obtain ⟨m,g,ψ,hg,hψ,hw,he⟩ := hw
  let L := fun x : Vec (d+m) => fun i : Fin d => x (Fin.castAdd m i)
  let R := fun x : Vec (d+m) => fun i : Fin m => x (Fin.natAdd d i)
  have hl : ContDiff ℝ 2 L := contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _
  have hr : ContDiff ℝ 2 R := contDiff_pi.mpr fun _ => contDiff_apply ℝ _ _
  refine ⟨d+m,Fin.append f g,fun x => φ (L x) + ψ (R x),append_test hf hg,
    (hφ.comp hl).add (hψ.comp hr),?_,?_⟩
  · intro ρ
    have el : L (origin ρ (Fin.append f g)) = origin ρ f := by
      funext i; simp [L,origin]
    have er : R (origin ρ (Fin.append f g)) = origin ρ g := by
      funext i; simp [R,origin]
    simp only [el,er,hv,hw]
  · intro ρ
    have el (b) : L (heatLine ρ (Fin.append f g) b) = heatLine ρ f b := by
      funext i; simp [L,heatLine,origin,heatVector]
    have er (b) : R (heatLine ρ (Fin.append f g) b) = heatLine ρ g b := by
      funext i; simp [R,heatLine,origin,heatVector]
    simp_rw [el,er]
    exact (hd ρ).add (he ρ)

def slotSum (K : ℝ → ℝ → ℝ) (ρ : FiniteMeasure ℝ) :=
  heatSlot K ρ + heatSlot (fun y z => K z y) ρ

theorem scalar_line (x v : ℝ) : HasDerivAt (fun b : ℝ => x+b*v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x

theorem tensor_cylinder {K : ℝ → ℝ → ℝ} (hk : SmoothSum K) :
    Cylinder (squarePair K) (slotSum K) := by
  induction hk with
  | pure f g hf hg kf kg =>
    have ht : ∀ i : Fin 2, Test (![f,g] i) := by
      intro i
      fin_cases i
      · exact Test.of_compact ⟨hf,kf⟩
      · exact Test.of_compact ⟨hg,kg⟩
    refine ⟨2,![f,g],fun x => x 0 * x 1,ht,
      (contDiff_apply ℝ _ _).mul (contDiff_apply ℝ _ _),?_,?_⟩
    · exact fun ρ => (square_pure f g ρ).symm
    · intro ρ
      have he : (fun y z => f z * g y) = (fun y z => g y * f z) := by
        funext y z; ring
      unfold slotSum
      rw [he,heatSlot_pure,heatSlot_pure]
      have h₁ := scalar_line (Gaussian.pair ρ f) (1/2 * Gaussian.pair ρ (deriv (deriv f)))
      have h₂ := scalar_line (Gaussian.pair ρ g) (1/2 * Gaussian.pair ρ (deriv (deriv g)))
      convert h₁.mul h₂ using 1
      · funext b
        simp [heatLine,origin,heatVector]
      simp only [driftPair]
      ring
  | @add K L hk hl ih ij =>
    have he : squarePair (fun x y => K x y + L x y) = fun ρ => squarePair K ρ + squarePair L ρ :=
      funext (square_add hk hl)
    have hd : slotSum (fun x y => K x y + L x y) = fun ρ => slotSum K ρ + slotSum L ρ := by
      funext ρ
      simp only [slotSum,heatSlot_add hk hl,heatSlot_add hk.swap hl.swap]
      ring
    rw [he,hd]
    exact ih.add ij

end Unified.NG
