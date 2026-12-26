import UltimateL_WoodinGHUnionSubrank
import UltimateL_WoodinGHMinimum

/-! Internal semilinearity and the restricted Wadge ranking in any full submodel with the same reals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable {L₀ : Structure.{0}} (Z₀ : L₀.Models ZF) (e₀ : FullMap L₀ M)
    {v₀ r₀ p₀ b₀ f₀ : L₀.Domain}
    (inside : Baire_d (kp_pair_l (ZF.modelsKP Z₀)) v₀ r₀)
    (outside : Baire_d J (e₀.map v₀) (e₀.map r₀))

include Z₀ e₀ inside outside in
theorem gh_union_semilinearity_down
    (semi : UnaryWadgeSemilinearity (D:=M) (e₀.map v₀) (e₀.map r₀)) :
    UnaryWadgeSemilinearity (D:=L₀) v₀ r₀ := by
  intro A B C ar br neg
  have comp : Cm_d (e₀.map r₀) (e₀.map A) (e₀.map C) := by
    intro y
    constructor
    · intro yc
      obtain ⟨z,zc,rfl⟩ := (e₀.full C _).mp yc
      obtain ⟨zr,no⟩ := (neg z).mp zc
      exact ⟨e₀.mem.mpr zr,fun h => no (e₀.mem.mp h)⟩
    rintro ⟨yr,no⟩
    obtain ⟨z,zr,rfl⟩ := (e₀.full r₀ _).mp yr
    exact e₀.mem.mpr ((neg z).mpr ⟨zr,fun h => no (e₀.mem.mpr h)⟩)
  rcases semi _ _ _ ((image_subset_iff_l e₀.map e₀.inj e₀.full).mpr ar)
      ((image_subset_iff_l e₀.map e₀.inj e₀.full).mpr br) comp with ba|cb
  · exact .inl ((reduces_iff_same_reals Z Z₀ e₀ inside outside).mpr ba)
  exact .inr ((reduces_iff_same_reals Z Z₀ e₀ inside outside).mpr cb)

include Z₀ e₀ inside outside in
set_option maxHeartbeats 3000000 in
theorem gh_union_rank_image
    (rank : RankedWadge (D:=L₀) v₀ r₀ p₀ b₀ f₀) :
    GhUnionSubrank (M:=M) (e₀.map v₀) (e₀.map r₀) (e₀.map p₀) (e₀.map b₀) (e₀.map f₀) := by
  obtain ⟨pow,_,fn,onto,cmp⟩ := rank
  have ent := image_entry_iff_l e₀.map e₀.inj e₀.full (KP.exists_pair (ZF.modelsKP Z₀)) Z.1
  refine ⟨?_,?_,?_,?_⟩
  · intro A ap
    obtain ⟨a,ha,rfl⟩ := (e₀.full _ _).mp ap
    exact (image_subset_iff_l e₀.map e₀.inj e₀.full).mpr ((pow _).mp ha)
  · intro A ap
    obtain ⟨a,ha,rfl⟩ := (e₀.full _ _).mp ap
    obtain ⟨i,ib,ai⟩ := fn.2.1 _ ha
    exact ⟨e₀.map i,e₀.mem.mpr ib,(ent _ _ _).mp ai⟩
  · intro i ib
    obtain ⟨n,nb,rfl⟩ := (e₀.full _ _).mp ib
    obtain ⟨a,ap,an⟩ := onto _ nb
    exact ⟨e₀.map a,e₀.mem.mpr ap,(ent _ _ _).mp an⟩
  intro A ap B bp i ib j jb ai bj
  obtain ⟨a,ha,rfl⟩ := (e₀.full _ _).mp ap
  obtain ⟨b,hb,rfl⟩ := (e₀.full _ _).mp bp
  obtain ⟨m,hm,rfl⟩ := (e₀.full _ _).mp ib
  obtain ⟨n,hn,rfl⟩ := (e₀.full _ _).mp jb
  have iff' := cmp _ ha _ hb _ hm _ hn ((ent _ _ _).mpr ai) ((ent _ _ _).mpr bj)
  have red (x y : L₀.Domain) := reduces_iff_same_reals Z Z₀ e₀ (A:=x) (B:=y) inside outside
  exact (and_congr (red a b).symm (not_congr (red b a).symm)).trans (iff'.trans e₀.mem.symm)

include Z₀ e₀ inside outside in
set_option maxHeartbeats 3200000 in
theorem gh_union_theta_image
    (semi : UnaryWadgeSemilinearity (D:=M) (e₀.map v₀) (e₀.map r₀))
    (rw : RankedWadge (D:=M) (e₀.map v₀) (e₀.map r₀) Q α G)
    (tb : Theta (kp_pair_l (ZF.modelsKP Z₀)) r₀ b₀)
    (pow : L₀.IsPowerSetOf p₀ r₀) :
    ∃ f, GhUnionSubrank (M:=M) (e₀.map v₀) (e₀.map r₀) (e₀.map p₀) (e₀.map b₀) (e₀.map f) := by
  obtain ⟨I,finite⟩ := ZF.fseq_space_exists_l J Z outside.1 (e₀.map v₀)
  obtain ⟨i,fi⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z₀)) Z₀ inside.1 v₀
  have mn := gh_degree_minimum_of_wadge_minimal Z outside finite semi rw.1
    (internal_minima_of_ranked_wadge Z rw)
  have mi := gh_degree_minimum_down Z Z₀ e₀ outside inside finite fi mn
  have sem := gh_union_semilinearity_down Z Z₀ e₀ inside outside semi
  obtain ⟨b,f,h⟩ := ranked_wadge_of_internal_minima Z₀ inside sem pow
    (gh_wadge_minimal_of_degree_minimum Z₀ inside fi pow mi)
  have eq := gh_union_ranked_theta Z₀ inside tb h sem
  subst b
  exact ⟨f,gh_union_rank_image Z Z₀ e₀ inside outside h⟩

#print axioms gh_union_semilinearity_down
#print axioms gh_union_rank_image
#print axioms gh_union_theta_image
end UltimateL.Intro.RankMarker
