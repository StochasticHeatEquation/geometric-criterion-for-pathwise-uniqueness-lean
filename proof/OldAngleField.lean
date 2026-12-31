import OldAngleSemantic

noncomputable section
namespace L29Grid.OldAngleSemantic
open Real MeasureTheory Theory05.Universal
open Unified.Theory07.Grid Unified.Theory07.Grid.Fixed
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

/-- The old staged 224-bit arithmetic, not the later direct rational H/A. -/
def betaI (j : ℕ) : Interval := rat j 1000
def oldH (j : ℕ) : Interval := divide one (add one (betaI j))
def oldA (j : ℕ) : Interval := divide (sub one (betaI j)) (add one (betaI j))
def oldGi (t : Interval) : Interval := Lanes.expI (divInt (neg (mul t t)) 2)
def oldWG (w : ℚ) (t : Interval) : Interval := mul (L29Grid.ri w) (oldGi t)
def oldDen (w : ℚ) (t : Interval) : Interval := add one (oldWG w t)
def oldU (w : ℚ) (t : Interval) : Interval := divide (oldWG w t) (oldDen w t)

def oldField (j : ℕ) (w : ℚ) (t : Interval) : Theory05.Fixed.Fields :=
  let U := oldU w t
  let W := Lanes.expI (sub (divInt (mul (oldA j) (mul t t)) 2)
    (mul (oldH j) (Lanes.logI (oldDen w t))))
  ⟨L29Grid.castI t,L29Grid.castI (oldGi t),L29Grid.castI W,
    L29Grid.castI (add (oldA j) (mul (oldH j) U)),
    L29Grid.castI (mul (mul (oldH j) U) (sub one U))⟩

theorem old_h_a_mem (j : ℕ) (hb : 0 < (add one (betaI j)).lo) :
    inside (oldH j) (general_hAt j) ∧
    inside (oldA j) (2*general_hAt j-1) := by
  have hB : inside (betaI j) ((j:ℝ)/1000) := by
    simpa [betaI] using rat_mem (j:ℤ) (by decide : (0:ℤ)<1000)
  have hp := add_mem one_mem hB
  have hh := divide_mem one_mem hp hb
  have ha := divide_mem (sub_mem one_mem hB) hp hb
  refine ⟨?_,?_⟩
  · exact hh
  · have he : (1-(j:ℝ)/1000)/(1+(j:ℝ)/1000) = 2*general_hAt j-1 := by
      unfold general_hAt
      have h : (1:ℝ)+(j:ℝ)/1000 ≠ 0 := by positivity
      field_simp
      <;> ring
    exact he ▸ ha

/-- The old field's own rounded values enclose the true Gaussian, true
factor and true first/second derivative fields. The two positive interval
denominators are precisely the per-node old Evaluated domain fields. -/
theorem old_field_mem (j : ℕ) (w : ℚ) {t : Interval} {v : ℝ}
    (ht : inside t v) (hb : 0 < (add one (betaI j)).lo)
    (hd : 0 < (oldDen w t).lo) :
    Theory05.Fixed.full (oldField j w t) (general_hAt j) (w:ℝ) v := by
  obtain ⟨hh,ha⟩ := old_h_a_mem j hb
  have hy : inside (mul t t) (v^2) := by rw [pow_two]; exact mul_mem ht ht
  have hg : inside (oldGi t) (Theory05.gauss v) := by
    unfold oldGi Theory05.gauss
    apply Lanes.expI_mem
    simpa only [neg_div, Int.cast_ofNat] using
      (divInt_mem (neg_mem hy) (by decide : (0:ℤ)<2))
  have hw := mul_mem (L29Grid.ri_mem w) hg
  have he := add_mem one_mem hw
  have hu := divide_mem hw he hd
  have hf := Lanes.expI_mem
    (sub_mem (divInt_mem (mul_mem ha hy) (by decide : (0:ℤ)<2))
      (mul_mem hh (Lanes.logI_mem he hd)))
  exact ⟨⟨L29Grid.cast_mem ht,L29Grid.cast_mem hf,L29Grid.cast_mem hg⟩,
    L29Grid.cast_mem (add_mem ha (mul_mem hh hu)),
    L29Grid.cast_mem (mul_mem (mul_mem hh hu) (sub_mem one_mem hu))⟩

/-- For the old point and whole cell interval values, the unchanged generic
linear enclosure proves exactly the universal Inputs used by general_entry. -/
theorem old_sample_sound {p : Theory05.Params} {q : Theory05.Fixed.Coeff} {j : ℕ}
    {w : ℚ} {t : ℝ} {pt cell : Interval}
    (hc : Theory05.Fixed.compatible q p) (hp : inside pt t)
    (hcell : ∀ u : ℝ, |u-t| ≤ 1/128 → inside cell u)
    (hb : 0 < (add one (betaI j)).lo)
    (hdp : 0 < (oldDen w pt).lo) (hdc : 0 < (oldDen w cell).lo) :
    Theory05.Inputs p (general_hAt j) (w:ℝ)
      (Theory05.Fixed.sample q (oldField j w pt) (oldField j w cell)
        (general_hAt j) (w:ℝ) t) :=
  Theory05.Fixed.sample_inputs hc (old_field_mem j w hp hb hdp).1
    (fun u hu => old_field_mem j w (hcell u hu) hb hdc)

#print axioms old_h_a_mem
#print axioms old_field_mem
#print axioms old_sample_sound
end L29Grid.OldAngleSemantic
