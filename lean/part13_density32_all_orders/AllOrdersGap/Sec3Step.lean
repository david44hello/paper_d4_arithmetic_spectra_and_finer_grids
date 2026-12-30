-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import AllOrdersGap.Sec3Slice

/-!
# One shortest orthogonal projection

For a shortest vector z, let d generate the subgroup of integers
`N * ⟪v,z⟫` as v ranges over S. Then `(N/d) • z` pairs integrally with S.
Rounding on the line through z forces `l = N/d` to be an integer. A vector
v attaining d splits S into its integer multiples and the section perpendicular
to z. This splitting lifts phases and identifies d as the new order.
-/

@[expose] public section
noncomputable section
namespace AllOrdersGap.Sec3Projections

open scoped InnerProductSpace
open Module

namespace Slice

variable {y : E4} {T : Slice y}

/-- Every lattice point on the shortest line is an integral multiple of z. -/
lemma Short.line (Z : T.Short) {c : ℝ} {a : ℤ} (h : Phase T.S y a (c • Z.z)) :
    ∃ j : ℤ, c = j := by
  let j := round c
  refine ⟨j, ?_⟩
  by_contra hc
  have hp := h.add (Z.ph.mul (-j))
  rw [Int.cast_neg, neg_smul, ← sub_eq_add_neg, ← sub_smul] at hp
  have hle := Z.min (T.W.smul_mem _ Z.mem) hp
    (smul_ne_zero (sub_ne_zero.mpr hc) Z.ne)
  rw [norm_smul, Real.norm_eq_abs, mul_pow] at hle
  have hh : |c - (j : ℝ)| ≤ 1 / 2 := abs_sub_round c
  have hlt : |c - (j : ℝ)| ^ 2 < 1 := by nlinarith [abs_nonneg (c - (j : ℝ))]
  exact (mul_lt_of_lt_one_left (sq_pos_of_pos (norm_pos_iff.mpr Z.ne)) hlt).not_ge hle

/-- A section basis vector dual to the primitive direction of the shortest vector. -/
structure Step (T : Slice y) extends T.Short where
  v : E4
  hv : v ∈ T.S
  l : ℕ
  d : ℕ
  hl : 0 < l
  hd : 0 < d
  prod : T.N = l*d
  pair : (l : ℝ) * ⟪v,z⟫_ℝ = 1
  split : ∀ w ∈ T.S, ∃ m : ℤ, w - (m : ℝ) • v ∈ T.cut z

lemma step (hdim : 0 < finrank ℝ T.W) : Nonempty T.Step := by
  obtain ⟨Z⟩ := T.shortest hdim
  have hn := T.pos
  have hn' : (0 : ℝ) < T.N := by positivity
  have hN := (T.ord T.N).mpr dvd_rfl
  have hint (v : E4) (hv : v ∈ T.S) : ∃ i : ℤ, (T.N : ℝ) * ⟪v,Z.z⟫_ℝ = i := by
    obtain ⟨a,ha⟩ := Z.ph v hv
    obtain ⟨b,hb⟩ := hN v hv
    push_cast at hb
    refine ⟨Z.u*b + T.N*a, ?_⟩
    push_cast
    linear_combination (T.N : ℝ) * ha + Z.u * hb
  let P := fun a : ℤ => ∃ w ∈ T.S, (T.N : ℝ) * ⟪w,Z.z⟫_ℝ = a
  have hsub : ∀ {a b : ℤ}, P a → P b → ∀ c : ℤ, P (a-c*b) := by
    rintro a b ⟨v,hv,ha⟩ ⟨w,hw,hb⟩ c
    refine ⟨_,T.submul v hv w hw c,?_⟩
    rw [inner_sub_left,real_inner_smul_left]
    push_cast
    linear_combination ha - c * hb
  have h0 : P 0 := ⟨0,T.zero,by simp⟩
  have hex : ∃ n : ℕ, 0 < n ∧ P n := by
    by_contra h
    apply Z.ne
    apply T.sep _ Z.mem
    intro v hv
    obtain ⟨a,ha⟩ := hint v hv
    have hpa : P a := ⟨v,hv,ha⟩
    rcases lt_trichotomy a 0 with hl | he | hg
    · exact (h ⟨(-a).toNat,by omega,by
        rw [Int.toNat_of_nonneg (by omega : 0 ≤ -a)]
        simpa using hsub h0 hpa 1⟩).elim
    · rw [he,Int.cast_zero] at ha
      exact (mul_eq_zero.mp ha).resolve_left hn'.ne'
    · exact (h ⟨a.toNat,by omega,by rwa [Int.toNat_of_nonneg hg.le]⟩).elim
  obtain ⟨d,hd,⟨v,hv,hv'⟩,hdvd⟩ := int_period P h0 hsub hex
  push_cast at hv'
  have hd' : (0 : ℝ) < d := by positivity
  have hph : Phase T.S y 0 (((T.N : ℝ) / d) • Z.z) := by
    intro w hw
    obtain ⟨i,hi⟩ := hint w hw
    obtain ⟨m,rfl⟩ := (hdvd i).mp ⟨w,hw,hi⟩
    push_cast at hi
    refine ⟨m, ?_⟩
    rw [real_inner_smul_right,Int.cast_zero,zero_mul,zero_add,div_mul_eq_mul_div,
      div_eq_iff hd'.ne',hi,mul_comm]
  obtain ⟨j,hj⟩ := Z.line hph
  have hjp : (0 : ℝ) < j := hj ▸ div_pos hn' hd'
  have hjp' : 0 < j := by exact_mod_cast hjp
  let l := j.toNat
  have hl : 0 < l := by unfold l; omega
  have he : (T.N : ℝ) / d = l := hj.trans (by exact_mod_cast (Int.toNat_of_nonneg hjp'.le).symm)
  have he' := (div_eq_iff hd'.ne').mp he
  have hp : (l : ℝ) * ⟪v,Z.z⟫_ℝ = 1 := by
    apply mul_left_cancel₀ hd'.ne'
    rw [mul_one,← mul_assoc,mul_comm (d : ℝ),← he',hv']
  refine ⟨⟨Z,v,hv,l,d,hl,hd,by exact_mod_cast he',hp,?_⟩⟩
  intro w hw
  obtain ⟨m,hm⟩ := hph w hw
  rw [he,real_inner_smul_right,Int.cast_zero,zero_mul,zero_add] at hm
  refine ⟨m,T.submul w hw v hv m,?_⟩
  rw [inner_sub_left,real_inner_smul_left]
  apply mul_left_cancel₀ (by positivity : (l : ℝ) ≠ 0)
  linear_combination hm - m * hp

namespace Step
variable (Z : T.Step)

lemma pair_ne : ⟪Z.v,Z.z⟫_ℝ ≠ 0 := by
  intro h
  have hh := Z.pair
  simp [h] at hh

lemma lift {x w : E4} {k : ℤ} (h : Phase (T.cut Z.z) x k w) :
    ∃ c : ℝ, Phase T.S x k (w + c • Z.z) := by
  let c := ((k : ℝ) * ⟪Z.v,x⟫_ℝ - ⟪Z.v,w⟫_ℝ) / ⟪Z.v,Z.z⟫_ℝ
  have he := div_mul_cancel₀ ((k : ℝ) * ⟪Z.v,x⟫_ℝ - ⟪Z.v,w⟫_ℝ) Z.pair_ne
  refine ⟨c,?_⟩
  intro v hv
  obtain ⟨m,hm⟩ := Z.split v hv
  obtain ⟨i,hi⟩ := h _ hm
  have h0 := hm.2
  simp only [inner_sub_left,real_inner_smul_left] at hi h0
  refine ⟨i, ?_⟩
  rw [inner_add_right,real_inner_smul_right]
  change c * _ = _ at he
  linear_combination hi + c * h0 + m * he

lemma integral : Phase T.S y 0 ((Z.l : ℝ) • Z.z) := by
  intro w hw
  obtain ⟨m,hm⟩ := Z.split w hw
  have h := hm.2
  rw [inner_sub_left,real_inner_smul_left] at h
  refine ⟨m, ?_⟩
  rw [real_inner_smul_right,Int.cast_zero,zero_mul,zero_add]
  linear_combination (Z.l : ℝ) * h + m * Z.pair

lemma du : (Z.d : ℤ) ∣ Z.u := by
  have hh := Z.ph.mul Z.l
  rw [Int.cast_natCast] at hh
  have h := (T.ord _).mp (hh.per Z.integral)
  rw [Z.prod, Nat.cast_mul] at h
  exact (mul_dvd_mul_iff_left (by exact_mod_cast Z.hl.ne' : (Z.l : ℤ) ≠ 0)).mp h

/-- Pairing with v exhibits d as an integer combination of u and N. -/
lemma combo : ∃ a b : ℤ, (Z.d : ℤ) = a * Z.u + b * T.N := by
  obtain ⟨a,ha⟩ := ((T.ord T.N).mpr dvd_rfl) Z.v Z.hv
  obtain ⟨b,hb⟩ := Z.ph Z.v Z.hv
  push_cast at ha
  refine ⟨a,b,?_⟩
  have : (Z.d : ℝ) = a * (Z.u : ℝ) + b * (T.N : ℝ) := by
    have hp : (T.N : ℝ) * ⟪Z.v,Z.z⟫_ℝ = Z.d := by
      rw [Z.prod,Nat.cast_mul,mul_comm (Z.l : ℝ),mul_assoc,Z.pair,mul_one]
    linear_combination (T.N : ℝ) * hb - hp + Z.u * ha
  exact_mod_cast this

lemma ord (k : ℤ) : Per (T.cut Z.z) y k ↔ (Z.d : ℤ) ∣ k := by
  constructor
  · intro hk
    obtain ⟨c,hc⟩ := Z.lift (per_iff.mp hk)
    rw [zero_add] at hc
    obtain ⟨i,rfl⟩ := Z.toShort.line hc
    have h := hc.add (Z.ph.mul (-i))
    rw [Int.cast_neg,neg_smul,add_neg_cancel] at h
    have h1 : (Z.d : ℤ) ∣ k + -i * Z.u :=
      dvd_trans (by rw [Z.prod,Nat.cast_mul]; exact dvd_mul_left _ _) ((T.ord _).mp (per_iff.mpr h))
    exact (dvd_add_left (dvd_mul_of_dvd_right Z.du (-i))).mp h1
  · rintro ⟨r,rfl⟩ w hw
    obtain ⟨a,b,he⟩ := Z.combo
    obtain ⟨m,hm⟩ := Z.ph w hw.1
    rw [hw.2] at hm
    obtain ⟨i,hi⟩ := ((T.ord T.N).mpr dvd_rfl) w hw.1
    rw [he]
    refine ⟨(-a*m + b*i)*r,?_⟩
    push_cast at *
    linear_combination -(a*r) * hm + b*r * hi

lemma perp_ortho {w : E4} (hw : w ∈ T.perp Z.z) : ⟪w,Z.z⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw.1

lemma lift_mem {w : E4} (hw : w ∈ T.perp Z.z) (c : ℝ) : w + c • Z.z ∈ T.W :=
  T.W.add_mem hw.2 (T.W.smul_mem _ Z.mem)

/-- For two lifts, the determinant of their mixed pairings with z clears
the projection denominator when multiplied by the square of the old scale. -/
lemma scale {v w : E4} {a b : ℤ} (hv : v ∈ T.perp Z.z) (ha : Phase (T.cut Z.z) y a v)
    (hw : w ∈ T.perp Z.z) (hb : Phase (T.cut Z.z) y b w) :
    ∃ i : ℤ, (T.C ^ 2 * ‖Z.z‖ ^ 2) * ⟪v,w⟫_ℝ = i := by
  obtain ⟨c,hc⟩ := Z.lift ha
  obtain ⟨e,he⟩ := Z.lift hb
  obtain ⟨i,hi⟩ := T.scale (Z.lift_mem hv c) hc (Z.lift_mem hw e) he
  obtain ⟨j,hj⟩ := T.scale (Z.lift_mem hv c) hc Z.mem Z.ph
  obtain ⟨k,hk⟩ := T.scale Z.mem Z.ph (Z.lift_mem hw e) he
  obtain ⟨l,hl⟩ := T.scale Z.mem Z.ph Z.mem Z.ph
  have hzw := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw.1
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    Z.perp_ortho hv,hzw,real_inner_self_eq_norm_sq,mul_zero,zero_add,add_zero] at hi hj hk hl
  refine ⟨l*i - j*k, ?_⟩
  push_cast
  rw [← hi,← hj,← hk,← hl]
  ring

def next : Slice y where
  S := T.cut Z.z
  W := T.perp Z.z
  sub := fun _ h => T.sub h.1
  mem := fun v hv =>
    ⟨Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hv.2,T.mem v hv.1⟩
  zero := ⟨T.zero,inner_zero_left _⟩
  submul := by
    intro v hv w hw a
    exact ⟨T.submul _ hv.1 _ hw.1 a, by rw [inner_sub_left,real_inner_smul_left,hv.2,hw.2]; ring⟩
  sep := by
    intro v hv h
    let c := ⟪Z.v,v⟫_ℝ / ⟪Z.v,Z.z⟫_ℝ
    have hc : c * ⟪Z.v,Z.z⟫_ℝ = ⟪Z.v,v⟫_ℝ := div_mul_cancel₀ _ Z.pair_ne
    have he : v - c • Z.z = 0 := by
      apply T.sep _ (T.W.sub_mem hv.2 (T.W.smul_mem _ Z.mem))
      intro w hw
      obtain ⟨i,hi⟩ := Z.split w hw
      have h1 := h _ hi
      have h2 := hi.2
      rw [inner_sub_right,real_inner_smul_right]
      rw [inner_sub_left,real_inner_smul_left] at h1 h2
      linear_combination h1 - c * h2 - i * hc
    have ho := Z.perp_ortho hv
    rw [sub_eq_zero.mp he,real_inner_smul_left,real_inner_self_eq_norm_sq] at ho
    rw [sub_eq_zero.mp he,(mul_eq_zero.mp ho).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr Z.ne)),zero_smul]
  N := Z.d
  pos := Z.hd
  ord := Z.ord
  C := T.C ^ 2 * ‖Z.z‖ ^ 2
  cp := mul_pos (sq_pos_of_pos T.cp) (sq_pos_of_pos (norm_pos_iff.mpr Z.ne))
  scale := Z.scale

lemma dim {m : ℕ} (hd : finrank ℝ T.W = m + 1) : finrank ℝ Z.next.W = m := by
  apply Submodule.finrank_add_inf_finrank_orthogonal' ((Submodule.span_singleton_le_iff_mem _ _).mpr Z.mem)
  rw [finrank_span_singleton Z.ne,hd,add_comm]

lemma successive (Y : Z.next.Short) : 3 * ‖Z.z‖ ^ 2 ≤ 4 * ‖Y.z‖ ^ 2 := by
  obtain ⟨c,hc⟩ := Z.lift Y.ph
  let j := round c
  have hp := hc.add (Z.ph.mul (-j))
  rw [Int.cast_neg,neg_smul,add_assoc,← sub_eq_add_neg,← sub_smul] at hp
  have he : ‖Y.z + (c - j) • Z.z‖ ^ 2 = ‖Y.z‖ ^ 2 + (c-j) ^ 2 * ‖Z.z‖ ^ 2 := by
    rw [norm_add_sq_real,real_inner_smul_right,Z.perp_ortho Y.mem,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    ring
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr Y.ne)
  have hne : Y.z + (c - j) • Z.z ≠ 0 := by
    intro h
    rw [h,norm_zero] at he
    nlinarith [mul_nonneg (sq_nonneg (c - j)) (sq_nonneg ‖Z.z‖)]
  have hle := Z.min (Z.lift_mem Y.mem _) hp hne
  rw [he] at hle
  have h1 : (c - (j : ℝ)) ^ 2 ≤ 1/4 := by
    obtain ⟨h1,h2⟩ := abs_le.mp (abs_sub_round c)
    dsimp [j]
    nlinarith
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖Z.z‖)]

end Step
end Slice
end AllOrdersGap.Sec3Projections
