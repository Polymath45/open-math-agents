import OMAStatements.S_mo_414216

-- Source: https://mathoverflow.net/questions/414216 (Tomita's answer to Bogdan Grechuk)
-- Statement formalized by yhay81. Shorter proof by MonMothma1ABY.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/362799
-- We apply the primitive norm-splitting rule twice.

open Zsqrtd

theorem OMA.solution : type_of% @OMA.S_mo_414216.main := by
  intro x y z t hy hz ht
  constructor
  · intro h
    let W : GaussianInt := ⟨1,x⟩
    have bound {u : GaussianInt} {a : ℤ} (ha : 0 < a) (d : u ∣ W) (e : u ∣ (a : GaussianInt)) :
        norm u ≤ a := by
      obtain ⟨b,hb⟩ := e
      obtain ⟨c,hc⟩ := d
      have eq : (a : GaussianInt) * star W = (norm u : GaussianInt) * (b * star c) := by
        rw [hb, hc, star_mul, norm_eq_mul_conj]
        ring
      apply Int.le_of_dvd ha
      exact ⟨(b * star c).re, by simpa [W, re_mul] using congrArg re eq⟩
    have part {w : GaussianInt} {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
        (hw : w ∣ W) (hn : a*b = norm w) :
        ∃ u v : GaussianInt, w = u*v ∧ a = norm u ∧ b = norm v := by
      have dv : w ∣ (a : GaussianInt)*b := ⟨star w, by rw [← Int.cast_mul, hn, norm_eq_mul_conj]⟩
      obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dv
      rw [norm_mul] at hn
      have hu' := bound ha ((dvd_mul_right u v).trans hw) hu
      have hv' := bound hb ((dvd_mul_left v u).trans hw) hv
      have e : a = norm u := by nlinarith [GaussianInt.norm_nonneg u]
      exact ⟨u,v,rfl,e,mul_left_cancel₀ ha.ne' (by rwa [← e] at hn)⟩
    obtain ⟨w,r,e,hw,hr⟩ := part (mul_pos hy hz) ht (dvd_refl W) (by simp [W,norm_def,← h,pow_two,add_comm])
    obtain ⟨u,v,g,hu,hv⟩ := part hy hz (e.symm ▸ dvd_mul_right w r : w ∣ W) hw
    rw [g] at e
    refine ⟨u.re,u.im,v.re,v.im,r.re,r.im,?_,?_,?_,?_,?_⟩
    · change _ = W.re
      rw [e, re_mul, re_mul, im_mul]
      ring
    · change W.im = _
      rw [e, im_mul, re_mul, im_mul]
      ring
    all_goals simp [hu,hv,hr,norm_def,pow_two]
  · rintro ⟨a,b,c,d,e,f,H,rfl,rfl,rfl,rfl⟩
    linear_combination -(a*c*e - f*a*d - f*b*c - b*d*e + 1) * H
